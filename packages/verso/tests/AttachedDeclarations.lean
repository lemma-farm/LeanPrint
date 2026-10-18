import LeanPrint.Core.Decode
import LeanPrintVerso.TeXBody
import LeanPrintVerso.Examples.Article
import LeanPrintVerso.Manual
import VersoBlog.Basic

open Lean LeanPrint.Core

def main : IO Unit := do
  let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile "tests/contract/valid-v5-attached.json")
  let planned ← IO.ofExcept <| decodePlan json
  let #[.attachedDeclarations owner attachments] := planned.blocks
    | throw <| IO.userError "Expected a compiler-produced attached object"
  let options : LeanPrintVerso.TeXBody.Options := {anchorNamespace := "article"}
  let rendered ← IO.ofExcept <| LeanPrintVerso.TeXBody.renderWithTrace planned options
  let tex := rendered.asString
  unless rendered.nextDeclarationOffset == 2 && rendered.nextHeadingOffset == 1 &&
      (tex.splitOn "\\PrintHeading{").length == 2 &&
      tex.contains "\\PrintWithMarginLabel{Coercions}{" &&
      !tex.contains "\\PrintAttachmentHeading" &&
      !tex.contains "\\begin{PrintAttachment}" &&
      !tex.contains "instCoeOut" do
    throw <| IO.userError "Attachment became a separately numbered or generated-name heading"
  for decl in #[owner] ++ attachments.map (·.declaration) do
    for label in #[LeanPrintVerso.TeXBody.declarationLabel decl options,
        LeanPrintVerso.TeXBody.declarationEndLabel decl options] do
      unless (tex.splitOn ("\\label{" ++ label ++ "}")).length == 2 do
        throw <| IO.userError "An attachment boundary lost its unique anchor"
  let paths := rendered.trace.filterMap fun event =>
    if (event.getObjValAs? String "kind").toOption == some "declaration" then
      (event.getObjValAs? String "path").toOption else none
  unless paths == #["block/0/owner/declaration", "block/0/attachment/0/declaration"] do
    throw <| IO.userError "Attachment traversal changed source order"
  let next := plan {title := "Next fragment", blocks := #[.declaration
    {owner.original with id := "Next", selectionKey := "next", title := "Next object"}]}
  let renderedNext ← IO.ofExcept <| LeanPrintVerso.TeXBody.renderWithTrace next { options with
    declarationOffset := rendered.nextDeclarationOffset
    headingOffset := some rendered.nextHeadingOffset }
  unless renderedNext.nextDeclarationOffset == 3 && renderedNext.nextHeadingOffset == 2 &&
      renderedNext.asString.contains "\\PrintHeading{02}{Next object}" do
    throw <| IO.userError "Subordinate attachments caused primary numbering to skip"
  let restart := plan {title := "Restart numbering", blocks := #[.declaration
    {owner.original with id := "Restart", selectionKey := "restart", newPage := true}]}
  let restarted ← IO.ofExcept <| LeanPrintVerso.TeXBody.renderWithTrace restart { options with
    declarationOffset := rendered.nextDeclarationOffset
    headingOffset := some 0 }
  unless restarted.asString.contains "\\clearpage" && restarted.nextHeadingOffset == 1 do
    throw <| IO.userError "Restarting primary numbering suppressed a requested page break"
  let article ← IO.ofExcept <| LeanPrintVerso.Examples.Article.renderWithTrace planned options
  unless article.trace == rendered.trace &&
      article.asString.contains (owner.original.title ++ " — Underlying structure") do
    throw <| IO.userError "Attachment continuation metadata was lost"
  let manual ← IO.ofExcept <| LeanPrintVerso.Generic.projectDocument
    (g := Verso.Genre.Manual) planned
  let blog ← IO.ofExcept <| LeanPrintVerso.Generic.projectDocument
    (g := Verso.Genre.Blog.Page) planned
  unless !manual.document.content.any (fun | .blockquote _ => true | _ => false) &&
      !blog.document.content.any (fun | .blockquote _ => true | _ => false) &&
      manual.document.content.any (fun
        | .para #[.bold #[.text caption]] => caption == attachments[0]!.caption
        | _ => false) do
    throw <| IO.userError "Generic Verso must retain attachment headings without indentation"
  IO.println "Attached declarations: one primary heading, numbering, anchors, traces and flush-left genre content pass"
