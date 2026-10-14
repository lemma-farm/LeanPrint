import LeanPrintVerso.TeXBody
import LeanPrintVerso.Examples.Article
import LeanPrintVerso.RenderTeX
import LeanPrint.Compiler

open Lean Elab Command Term LeanPrint.Core Verso.Output

private def contains (text part : String) : Bool := decide ((text.splitOn part).length > 1)

namespace IndependentFragments

theorem sameTheorem (n : Nat) : n = n := rfl

-- These are separate compiler invocations, as in two independent article
-- widgets. The structural keys coincide; host selection identities do not.
elab "#compile_embedded_fragments" : command => do
  let left ← liftTermElabM <| LeanPrint.Compiler.compileDeclaration {
    name := ``sameTheorem, occurrenceId := "article/left", title := some "Left theorem" }
  let right ← liftTermElabM <| LeanPrint.Compiler.compileDeclaration {
    name := ``sameTheorem, occurrenceId := "article/right", title := some "Right theorem" }
  unless left.declaration.occurrenceKey == right.declaration.occurrenceKey do
    throwError "Regression fixture must use coinciding independently compiled structural keys"
  let leftPlan ← ofExcept <| LeanPrint.Compiler.compileDocument {
    left.compilation.document with
    blocks := #[.section "fragment" "Left section" 1 left.compilation.document.blocks] }
  let rightPlan ← ofExcept <| LeanPrint.Compiler.compileDocument {
    right.compilation.document with
    blocks := #[.section "fragment" "Right section" 1 right.compilation.document.blocks] }
  let options : LeanPrintVerso.TeXBody.Options := {
    anchorNamespace := "article/%α", sectionOffset := 3 }
  let a ← ofExcept <| LeanPrintVerso.TeXBody.renderWithTrace leftPlan.planned options
  let next := {options with
    declarationOffset := a.nextDeclarationOffset
    sectionOffset := a.nextSectionOffset}
  let b ← ofExcept <| LeanPrintVerso.TeXBody.renderWithTrace rightPlan.planned next
  unless a.nextDeclarationOffset == 1 && b.nextDeclarationOffset == 2 &&
      a.nextSectionOffset == 4 && b.nextSectionOffset == 5 &&
      contains a.asString "\\PrintHeading{01}{Left theorem}" &&
      contains b.asString "\\PrintHeading{02}{Right theorem}" &&
      contains a.asString "\\PrintSection{4}{Left section}" &&
      contains b.asString "\\PrintSection{5}{Right section}" do
    throwError "Host declaration/section numbering did not continue across fragments"
  -- Independently specified UTF-8 hex expectations include unsafe TeX input.
  let expectedLeft := "host:61727469636c652f25ceb1:selection:61727469636c652f6c656674"
  let expectedRight := "host:61727469636c652f25ceb1:selection:61727469636c652f7269676874"
  unless LeanPrintVerso.TeXBody.declarationAnchor left.declaration options == expectedLeft &&
      LeanPrintVerso.TeXBody.declarationAnchor right.declaration options == expectedRight do
    throwError "Host anchor encoding lost namespace or selection identity"
  for (rendered, expected) in #[(a, expectedLeft), (b, expectedRight)] do
    unless contains rendered.asString ("\\label{decl:" ++ expected ++ "}") &&
        contains rendered.asString ("\\label{decl-end:" ++ expected ++ "}") do
      throwError "Rendered labels do not match the public resolver"
  let anotherNamespace := {options with anchorNamespace := "other/article"}
  unless LeanPrintVerso.TeXBody.declarationAnchor left.declaration options !=
      LeanPrintVerso.TeXBody.declarationAnchor left.declaration anotherNamespace do
    throwError "Independent namespaces aliased the same host occurrence"
  let structural := {left.declaration with original := {left.declaration.original with selectionKey := ""}}
  unless LeanPrintVerso.TeXBody.declarationAnchor structural options !=
      LeanPrintVerso.TeXBody.declarationAnchor
        {structural with original := {structural.original with selectionKey := structural.occurrenceKey}} options do
    throwError "Structural and selection identities aliased"
  let defaultBody ← ofExcept <| LeanPrintVerso.TeXBody.renderWithTrace leftPlan.planned
  unless defaultBody.trace == a.trace && !contains defaultBody.asString "\\phantomsection" do
    throwError "Host anchor/numbering options changed the semantic trace or default anchor behavior"
  let article ← ofExcept <| LeanPrintVerso.Examples.Article.renderWithTrace leftPlan.planned options
  let compatibility ← ofExcept <| LeanPrintVerso.RenderTeX.renderWithTrace leftPlan.planned options
  unless article.asString == compatibility.asString && contains article.asString a.asString do
    throwError "Article/compatibility entry points lost host rendering options"
  let combined := a.asString ++ b.asString ++
    "\\par Left page: \\pageref{decl:" ++ expectedLeft ++ "}. Right page: \\pageref{decl:" ++ expectedRight ++ "}.\n"
  let tex := article.asString.replace a.asString combined
  -- Store the real compiler-produced composed document for a physical PDF run.
  elabCommand (← `(command| def $(mkIdent `composedFixture) : String := $(quote tex)))

#compile_embedded_fragments

end IndependentFragments

private def document : Document := {
  title := "Host & title"
  blocks := #[.paragraph "A host-owned document.", .formula {tex := "x=x"}]
}

-- General plans may have no known selection inventory. Their distinct
-- structural occurrences can legitimately retain repeated selection keys;
-- a host anchor policy must reject the resulting label collision explicitly.
private def checkUnknownSelectionAnchors : Except String Unit := do
  let declaration : LeanPrint.Core.Declaration := {
    id := "repeated", selectionKey := "same", title := "Repeated"
    kind := .theorem, body := .formula {tex := "x=x"} }
  let planned := plan {
    title := "Unknown selection inventory"
    blocks := #[.declaration declaration,
      .section "nested" "Nested" 1 #[.inclusion "included" #[.declaration declaration]]] }
  validatePlannedDocument planned
  if planned.coverage.selectionKnown then throw "Regression requires an unknown selection inventory"
  -- The default structural identity policy remains valid for the same plan.
  let _ ← LeanPrintVerso.TeXBody.renderWithTrace planned
  match LeanPrintVerso.TeXBody.renderWithTrace planned {anchorNamespace := "host"} with
  | .ok _ => throw "Namespaced rendering accepted colliding selection anchors"
  | .error message =>
    unless message == "Duplicate declaration anchor: host:686f7374:selection:73616d65; use distinct host selection identities or namespaces" do
      throw s!"Unexpected anchor collision diagnostic: {message}"

def main (args : List String) : IO Unit := do
  IO.ofExcept checkUnknownSelectionAnchors
  let planned := plan document
  let body ← IO.ofExcept <| LeanPrintVerso.TeXBody.renderWithTrace planned
  let article ← IO.ofExcept <| LeanPrintVerso.Examples.Article.renderWithTrace planned
  let compatibility ← IO.ofExcept <| LeanPrintVerso.RenderTeX.renderWithTrace planned
  for forbidden in #["\\documentclass", "\\begin{document}", "\\setmainfont", "\\pagestyle"] do
    if contains body.asString forbidden || contains LeanPrintVerso.TeXBody.defaultStyle forbidden then
      throw <| IO.userError s!"Document host policy leaked into TeX body/style: {forbidden}"
  unless contains body.asString "x=x" && contains body.asString "A host-owned document." do
    throw <| IO.userError "Embedding lost mathematical/prose content"
  unless article.trace == body.trace && compatibility.trace == body.trace &&
      article.asString == compatibility.asString && contains article.asString body.asString do
    throw <| IO.userError "Example assembly changed traversal or body output"
  let customHost : TeX := .seq #[.raw "\\documentclass{report}\n\\begin{document}\n",
    body.body, .raw "\\end{document}\n"]
  unless contains customHost.asString "\\documentclass{report}" &&
      !contains customHost.asString "a4paper" do
    throw <| IO.userError "Embedding selected the example's document class"
  match args with
  | [] => pure ()
  | [path] => IO.FS.writeFile path IndependentFragments.composedFixture
  | _ => throw <| IO.userError "usage: lean --run TeXEmbedding.lean [OUTPUT.tex]"
  IO.println "TeX embedding: independent compiler fragments, host anchors/numbering, wrapper, compatibility and trace checks passed"
