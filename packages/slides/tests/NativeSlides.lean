import LeanPrintVerso.Slides
import HostCases

open Verso.Doc
open LeanPrint.Core

private def span : SourceSpan :=
  { file := "Slides.lean", startByte := 0, endByte := 3, text := "a+b" }

private def math : Formula :=
  { tex := "a+b", display := true, source := some span,
    provenance := .literal span, references := #["Math.add"] }

private def fallback : Formula :=
  { tex := "\\LeanCode{unknown_x}", leanFallback := some "unknown_x" }

private def mixedEquation : Formula :=
  { tex := "a := ", display := true,
    equation := some (EquationParts.mk { tex := "a" }
      { tex := "\\LeanCode{unknown_rhs}", leanFallback := some "unknown_rhs" }) }

private def sharedHostBlocks : Array (Block VersoSlides.Slides) :=
  LeanPrintVerso.Generic.logicalBlocksWith
    LeanPrintVerso.Slides.formulaInline LeanPrintVerso.Slides.formulaBlock
    LeanPrintVerso.HostCases.namelessGroupedScope

private def slide : Part VersoSlides.Slides := .mk
  #[.text "Formula"] "Formula" none
  (#[LeanPrintVerso.Slides.formulaBlock math,
    LeanPrintVerso.Slides.formulaBlock fallback,
    LeanPrintVerso.Slides.formulaBlock mixedEquation,
    LeanPrintVerso.Slides.formulaBlock LeanPrintVerso.HostCases.emptyFallback,
    LeanPrintVerso.Slides.formulaBlock LeanPrintVerso.HostCases.emptyEquation] ++
    sharedHostBlocks) #[]

private def document : Part VersoSlides.Slides := .mk
  #[.text "LeanPrint slides"] "LeanPrint slides" none #[] #[slide]

private def projectedSlidesWork : Bool :=
  let input : Document := { title := "Projected slides", blocks := #[
    .section "formula" "Formula" 1 #[.formula math] ] }
  match LeanPrintVerso.Slides.projectDocument (LeanPrint.Core.plan input) with
  | .ok p => p.document.subParts.size == 1
  | .error _ => false

#guard projectedSlidesWork

def main : IO UInt32 := do
  let out : System.FilePath := "/home/jaume/Projects/LeanPrint/experiments/verso/output/slides-test"
  let code ← VersoSlides.slidesMain
    (LeanPrintVerso.Slides.config { outputDir := out }) document
  if code != 0 then return code
  let html ← IO.FS.readFile (out / "index.html")
  let css ← IO.FS.readFile (out / "leanprint-math.css")
  let has (s needle : String) : Bool := (s.splitOn needle).length > 1
  if !(has html "data-source=\"a+b\"" && has html "Math.add" && has html "math display") then
    IO.eprintln "missing source, binding, or display math in slides HTML"; return 1
  if !(has html "leanprint-fallback\">unknown_x</code>") then
    IO.eprintln "missing readable Lean fallback in slides"; return 1
  if !(has html "leanprint-equation" &&
       has html "leanprint-fallback\">unknown_rhs</code>") then
    IO.eprintln "mixed equation lost in slides"; return 1
  if !(has html "leanprint-fallback\">empty_formula</code>" &&
       has html "leanprint-fallback\">empty_lhs</code>" &&
       has html "leanprint-fallback\">empty_rhs</code>" &&
       !(has html "[math unavailable]")) then
    IO.eprintln "empty-TeX Lean fallback missing from Slides HTML"; return 1
  if !(has html "<code class=\"math inline\">x,y \\in X</code>" &&
       !(has html "<p>: ")) then
    IO.eprintln "nameless grouped binding is missing or gained a prefix"; return 1
  if !(has css ".leanprint-math") then
    IO.eprintln "missing slides CSS"; return 1
  IO.println "Slides HTML, source payload, and CSS checks passed"
  return 0
