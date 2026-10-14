import LeanPrintVerso.Blog
import VersoBlog.Template
import VersoBlog.Traverse
import HostCases

open Lean Verso Doc
open Verso.Genre Blog
open LeanPrint.Core

private def span : LeanPrint.Core.SourceSpan :=
  { file := "Blog.lean", startByte := 10, endByte := 13, text := "u+v" }

private def math : Formula :=
  { tex := "u+v", display := true, source := some span,
    provenance := .literal span, references := #["Math.add"] }

private def fallback : Formula :=
  { tex := "\\LeanCode{unknown_x}", leanFallback := some "unknown_x" }

private def mixedEquation : Formula :=
  { tex := "u := ", display := true,
    equation := some (EquationParts.mk { tex := "u" }
      { tex := "\\LeanCode{unknown_rhs}", leanFallback := some "unknown_rhs" }) }

private def pageHostBlocks : Array (Block Page) :=
  LeanPrintVerso.Generic.logicalBlocksWith
    LeanPrintVerso.Blog.formulaInline LeanPrintVerso.Blog.formulaBlock
    LeanPrintVerso.HostCases.namelessGroupedScope

private def postHostBlocks : Array (Block Post) :=
  LeanPrintVerso.Generic.logicalBlocksWith
    LeanPrintVerso.Blog.formulaInline LeanPrintVerso.Blog.formulaBlock
    LeanPrintVerso.HostCases.namelessGroupedScope

private def page : Part Page := .mk
  #[.text "Blog adapter"] "Blog adapter" none
  (#[LeanPrintVerso.Blog.formulaBlock math,
    LeanPrintVerso.Blog.formulaBlock fallback,
    LeanPrintVerso.Blog.formulaBlock mixedEquation,
    LeanPrintVerso.Blog.formulaBlock LeanPrintVerso.HostCases.emptyFallback,
    LeanPrintVerso.Blog.formulaBlock LeanPrintVerso.HostCases.emptyEquation] ++
    pageHostBlocks) #[]

private def postNode : Block Post := LeanPrintVerso.Blog.formulaBlock math

private def post : Part Post := .mk
  #[.text "Blog post"] "Blog post" none
  (#[postNode,
    LeanPrintVerso.Blog.formulaBlock LeanPrintVerso.HostCases.emptyFallback,
    LeanPrintVerso.Blog.formulaBlock LeanPrintVerso.HostCases.emptyEquation] ++
    postHostBlocks) #[]

private def projectedPageWorks : Bool :=
  let input : Document := { title := "Projected Blog", blocks := #[
    .section "math" "Math" 1 #[.formula math] ] }
  match LeanPrintVerso.Blog.projectDocument (g := Page) (LeanPrint.Core.plan input) with
  | .ok p => p.document.subParts.size == 1
  | .error _ => false

#guard projectedPageWorks

def main : IO UInt32 := do
  let components := LeanPrintVerso.Blog.components
  let ctxt : Blog.TraverseContext := { config := {}, components }
  let state : Blog.TraverseState := { remoteContent := {} }
  Verso.withLogger fun logger => do
    let (_traversed, state) ←
      ((Page.traverse page : Blog.TraverseM (Part Page)) ctxt state) |>.run logger
    unless state.cssFiles.any (·.1 == "leanprint-math.css") do
      throw <| IO.userError "Blog traversal did not collect component CSS"
    let (((html, _hover), _componentState)) ←
      (Page.toHtml (m := ComponentM) {} ctxt state {} {} {} page .empty
        |>.run components |>.run {}) |>.run logger
    let rendered := html.asString
    IO.FS.writeFile "/home/jaume/Projects/LeanPrint/experiments/verso/output/blog-page.html" rendered
    let has (needle : String) := (rendered.splitOn needle).length > 1
    if !(has "data-source=\"u+v\"" && has "Math.add" && has "math display" &&
         has "leanprint-fallback\">unknown_x</code>" &&
         has "leanprint-equation" &&
         has "leanprint-fallback\">unknown_rhs</code>") then
      throw <| IO.userError "missing native Blog Page component output"
    if !(has "leanprint-fallback\">empty_formula</code>" &&
         has "leanprint-fallback\">empty_lhs</code>" &&
         has "leanprint-fallback\">empty_rhs</code>" &&
         has "<code class=\"math inline\">x,y \\in X</code>" &&
         !has "<p>: " && !has "[math unavailable]") then
      throw <| IO.userError "Blog Page lost an empty-TeX fallback or nameless grouped binding"
    let (((postHtml, _hover), _componentState)) ←
      (Post.toHtml (m := ComponentM) {} ctxt state {} {} {} post .empty
        |>.run components |>.run {}) |>.run logger
    let postRendered := postHtml.asString
    IO.FS.writeFile "/home/jaume/Projects/LeanPrint/experiments/verso/output/blog-post.html" postRendered
    let hasPost (needle : String) := (postRendered.splitOn needle).length > 1
    unless hasPost "data-source=\"u+v\"" &&
        hasPost "leanprint-fallback\">empty_formula</code>" &&
        hasPost "leanprint-fallback\">empty_lhs</code>" &&
        hasPost "leanprint-fallback\">empty_rhs</code>" &&
        hasPost "<code class=\"math inline\">x,y \\in X</code>" &&
        !hasPost "<p>: " && !hasPost "[math unavailable]" do
      throw <| IO.userError "Blog Post lost an empty-TeX fallback or nameless grouped binding"
    IO.println "Blog Page/Post HTML and CSS traversal checks passed"
