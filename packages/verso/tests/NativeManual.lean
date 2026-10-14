import LeanPrintVerso.Manual
import LeanPrintVerso.Generic
import VersoBlog.Basic
import HostCases

open Lean Verso Doc
open Verso.Genre Manual
open LeanPrint.Core

private def span : LeanPrint.Core.SourceSpan :=
  { file := "Example.lean", startByte := 12, endByte := 28,
    text := "fun x => x + x" }

private def math : Formula :=
  { tex := "x+x", display := true, source := some span,
    provenance := .literal span, references := #["Math.add"],
    fragments := #[.reference { id := "ref-1", declaration := some "Math.add" }
      #[.text "x"], .text "+x"] }

private def fallback : Formula :=
  { tex := "\\LeanCode{unknown_x}", leanFallback := some "unknown_x", provenance := .unknown }

private def mixedEquation : Formula :=
  { tex := "x := ", display := true,
    equation := some (EquationParts.mk { tex := "x" }
      { tex := "\\LeanCode{unknown_rhs}", leanFallback := some "unknown_rhs" }) }

-- The common projection typechecks for two unrelated genres.
private def genericManual : Block Genre.Manual :=
  LeanPrintVerso.Generic.formulaBlock math

private def genericBlogPage : Block Verso.Genre.Blog.Page :=
  LeanPrintVerso.Generic.formulaBlock math

private def genericBlogPost : Block Verso.Genre.Blog.Post :=
  LeanPrintVerso.Generic.formulaBlock math

private def genericFallbackWorks : Bool :=
  match LeanPrintVerso.Generic.formulaInline (g := Genre.Manual) fallback with
  | .code s => s == "unknown_x"
  | _ => false

#guard genericFallbackWorks

private def genericEquationWorks : Bool :=
  match LeanPrintVerso.Generic.formulaInline (g := Genre.Manual) mixedEquation with
  | .concat xs => xs.size == 3
  | _ => false

#guard genericEquationWorks

private def alternativesRemainNumbered : Bool :=
  let group : PlannedLogical := .group .alternatives "Cases"
    #[.formula math, .formula mixedEquation]
  (LeanPrintVerso.Generic.logicalBlocksWith
    (g := Genre.Manual) LeanPrintVerso.Generic.formulaInline
    LeanPrintVerso.Generic.formulaBlock group).any fun
      | .ol .. => true
      | _ => false

#guard alternativesRemainNumbered

private def plannedBindingNoDuplicatePrefix : Bool :=
  let original : Binding :=
    { id := "binder-x", name := "x", display := { tex := "x:X" },
      type := { tex := "X" } }
  let binding : PlannedBinding :=
    { id := original.id, tex := "x:X", formula := original.display,
      typeTex := "X", isProp := false, role := "parameter",
      originalBinding := original }
  let scope : PlannedLogical :=
    .scope "For every" false #[binding] "" (.formula math) false false
  (LeanPrintVerso.Generic.logicalBlocksWith
    (g := Genre.Manual) LeanPrintVerso.Generic.formulaInline
    LeanPrintVerso.Generic.formulaBlock scope).any fun
      | .para #[.math _ "x:X"] => true
      | _ => false

#guard plannedBindingNoDuplicatePrefix

-- Proof bindings identify planned premises; rendering both would repeat the proposition.
private def assumptionRendersPremiseOnce : Bool :=
  let original : Binding :=
    { id := "proof-h", name := "h", display := { tex := "h : P" },
      type := { tex := "P" } }
  let binding : PlannedBinding :=
    { id := original.id, tex := "h : P", formula := original.type,
      typeTex := "P", isProp := true, role := "proof",
      originalBinding := original }
  let premise : PlannedLogical :=
    .scope "For every" false #[] "" (.formula { tex := "P" }) false false
  let assumption : PlannedLogical :=
    .assumption "Assume" #[binding] #[premise] "Then" (.formula math)
  let blocks := LeanPrintVerso.Generic.logicalBlocksWith
    (g := Genre.Manual) LeanPrintVerso.Generic.formulaInline
    LeanPrintVerso.Generic.formulaBlock assumption
  let pCount := (blocks.filter fun
    | .para #[.math _ "P"] => true
    | _ => false).size
  pCount == 1 && blocks.size == 5

#guard assumptionRendersPremiseOnce

private def equivalenceKeepsArrow : Bool :=
  let group : PlannedLogical := .group .equivalence "Equivalent"
    #[.formula math, .formula mixedEquation]
  (LeanPrintVerso.Generic.logicalBlocksWith
    (g := Genre.Manual) LeanPrintVerso.Generic.formulaInline
    LeanPrintVerso.Generic.formulaBlock group).any fun
      | .para #[.text "⇔"] => true
      | _ => false

#guard equivalenceKeepsArrow

private def payloadRoundTrip : Bool :=
  match LeanPrintVerso.Manual.formulaBlock math with
  | .other b _ =>
    match fromJson? (α := Formula) b.data with
    | .error _ => false
    | .ok f =>
      f.tex == math.tex && f.source.map (·.text) == some span.text &&
      f.references == math.references &&
      (Lean.toJson f.fragments).compress == (Lean.toJson math.fragments).compress
  | _ => false

#guard payloadRoundTrip

private def plannedDocument : PlannedDocument :=
  LeanPrint.Core.plan {
    title := "Projected", blocks := #[
      LeanPrint.Core.Block.section "one" "One" 1 #[
        .formula math, .paragraph "The same formula is displayed above." ] ] }

private def projectionWorks : Bool :=
  match LeanPrintVerso.Manual.projectDocument plannedDocument with
  | .ok p => p.document.subParts.size == 1 && p.plan.blocks.size == 1
  | .error _ => false

#guard projectionWorks

private def rejectsOrderLoss : Bool :=
  let input : Document := { title := "Order", blocks := #[
    .section "one" "One" 1 #[], .paragraph "must come after" ] }
  match LeanPrintVerso.Generic.projectDocument (g := Genre.Manual)
    (LeanPrint.Core.plan input) with
  | .error _ => true
  | .ok _ => false

#guard rejectsOrderLoss

private def flatProjectionKeepsOrder : Bool :=
  let input : Document := { title := "Order", blocks := #[
    .section "one" "One" 1 #[], .paragraph "must come after" ] }
  let output := LeanPrintVerso.Generic.projectFlatDocument (g := Genre.Manual)
    (LeanPrint.Core.plan input)
  let blocks : Array (Block Genre.Manual) := output.document.content
  blocks.size == 2 &&
    (match blocks[0]! with
      | .para #[.bold #[.text "One"]] => true
      | _ => false) &&
    (match blocks[1]! with
      | .para #[.text "must come after"] => true
      | _ => false)

#guard flatProjectionKeepsOrder

private def sharedHostBlocks : Array (Block Genre.Manual) :=
  LeanPrintVerso.Generic.logicalBlocksWith
    LeanPrintVerso.Manual.formulaInline LeanPrintVerso.Manual.formulaBlock
    LeanPrintVerso.HostCases.namelessGroupedScope

private def chapter : Part Genre.Manual := .mk
  #[.text "Adapter test"] "Adapter test" none
  (#[LeanPrintVerso.Manual.formulaBlock math,
    .para #[.text "Inline: ", LeanPrintVerso.Manual.formulaInline { math with display := false }],
    LeanPrintVerso.Manual.formulaBlock fallback,
    LeanPrintVerso.Manual.formulaBlock mixedEquation,
    LeanPrintVerso.Manual.formulaBlock LeanPrintVerso.HostCases.emptyFallback,
    LeanPrintVerso.Manual.formulaBlock LeanPrintVerso.HostCases.emptyEquation] ++
    sharedHostBlocks) #[]

private def document : Part Genre.Manual := .mk
  #[.text "LeanPrint Verso test"] "LeanPrint Verso test" none #[] #[chapter]

def main : IO UInt32 := do
  let out : System.FilePath := "/home/jaume/Projects/LeanPrint/experiments/verso/output/package-test"
  let code ← manualMain document (options := [])
    (config := { destination := out, emitTeX := true,
                 emitHtmlSingle := .immediately, emitHtmlMulti := .no })
  if code != 0 then return code
  let html ← IO.FS.readFile (out / "html-single" / "index.html")
  let tex ← IO.FS.readFile (out / "tex" / "main.tex")
  let css ← IO.FS.readFile (out / "html-single" / "-verso-data" / "leanprint-math.css")
  let has (s needle : String) : Bool := (s.splitOn needle).length > 1
  if !(has html "data-source=\"fun x =&gt; x + x\"" ||
       has html "data-source=\"fun x => x + x\"") then
    IO.eprintln "missing exact source in HTML"; return 1
  if !(has html "Math.add") then
    IO.eprintln "missing binding reference in serialized payload"; return 1
  if !(has tex "\\[x+x\\]" && has tex "$x+x$") then
    IO.eprintln "missing display or inline TeX"; return 1
  if !(has html "leanprint-fallback\">unknown_x</code>" && has tex "unknown_x" &&
       !(has tex "LeanCode")) then
    IO.eprintln "missing readable Lean fallback"; return 1
  if !(has html "leanprint-equation" &&
       has html "leanprint-fallback\">unknown_rhs</code>" &&
       has tex "unknown_rhs" && has tex "$x$" && !(has tex "LeanCode")) then
    IO.eprintln "mixed TeX and Lean equation was flattened"; return 1
  if !(has html "leanprint-fallback\">empty_formula</code>" &&
       has html "leanprint-fallback\">empty_lhs</code>" &&
       has html "leanprint-fallback\">empty_rhs</code>" &&
       has tex "empty_formula" && has tex "empty_lhs" && has tex "empty_rhs" &&
       !(has html "[math unavailable]") && !(has tex "[math unavailable]")) then
    IO.eprintln "empty-TeX Lean fallback missing from Manual HTML or TeX"; return 1
  if !(has html "<code class=\"math inline\">x,y \\in X</code>" &&
       has tex "$x,y \\in X$" && !(has html "<p>: ")) then
    IO.eprintln "nameless grouped binding is missing or gained a prefix"; return 1
  if !(has css ".leanprint-math") then
    IO.eprintln "missing CSS asset"; return 1
  IO.println "Manual HTML, TeX, source payload, and CSS checks passed"
  return 0
