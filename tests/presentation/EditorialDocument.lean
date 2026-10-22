import LeanPrint.Compile
import LeanPrint.Core.Decode
import LeanPrint.Presentation
import LeanPrintVerso.TeXBody

/-! A source-backed check that curated prose and grouped declarations remain
ordered, checked presentation rather than vanishing during legacy ingress. -/
namespace EditorialDocument
open Lean LeanPrint.Core

def firstValue : Nat := 1
def secondValue : Nat := 2

tex_section "An authored section"
#render_note "The two definitions share this editorial scope."
#render_group [firstValue, secondValue] as "Two values" note "A group note."
#render_note "The section concludes here."

open Lean Elab Command in
run_cmd do
  let raw ← LeanPrint.prettyDocument "Editorial document"
  let .ok notes := raw.getObjValAs? (Array Json) "notes"
    | throwError "Exporter omitted authored notes"
  unless notes.size == 2 do throwError "Exporter lost authored notes"
  let .ok declarations := raw.getObjValAs? (Array Json) "declarations"
    | throwError "Exporter omitted declarations"
  unless declarations.size == 2 do throwError "Exporter lost grouped members"
  let .ok group := declarations[0]!.getObjVal? "group"
    | throwError "Exporter omitted editorial group"
  let .ok groupTitle := group.getObjValAs? String "title"
    | throwError "Exporter omitted group title"
  unless groupTitle == "Two values" do
    throwError "Exporter lost the group heading"
  let doc ← match LeanPrint.Bridge.Legacy.document raw with
    | .ok doc => pure doc
    | .error error => throwError "Bridge: {error}"
  let .ok () := validate doc | throwError "Invalid editorial document"
  let planned := plan doc
  let .ok () := validatePlannedDocument planned | throwError "Invalid planned editorial document"
  let .ok _ := LeanPrint.Core.decodePlan planned.toJson
    | throwError "Native decoder lost editorial structure"
  let #[.section _ _ _ children] := planned.blocks
    | throwError "Expected one authored section"
  let #[.paragraph before, .editorialGroup _ title note members, .paragraph after] := children
    | throwError "Notes and group changed source order"
  unless before.startsWith "The two" && after.startsWith "The section" &&
      title == "Two values" && note == "A group note." && members.size == 2 do
    throwError "Editorial structure changed during planning"
  let .ok rendered := LeanPrintVerso.TeXBody.renderWithTrace planned
    | throwError "Native TeX renderer rejected editorial group"
  unless (rendered.asString.splitOn "Two values").length == 2 &&
      (rendered.asString.splitOn "A group note.").length == 2 do
    throwError "Native TeX omitted or duplicated editorial content"
  liftIO <| IO.FS.writeFile "output/acceptance/editorial-plan.json"
    (planned.toJson.pretty ++ "\n")

-- A glyph mapping changes literal mathematical tokens, never TeX command
-- names. Native and browser projection therefore share the same boundary.
private def glyphDocument : Document := {
  title := "Glyph tokens"
  assets := {glyphs := Json.mkObj [("a", toJson "\\bar{a}"), ("ū", toJson "\\bar{u}")]}
  blocks := #[.formula {tex := "\\alpha+a+ū"}]
}

#guard match LeanPrintVerso.TeXBody.renderWithTrace (plan glyphDocument) with
  | .ok rendered => rendered.asString.contains "\\alpha+\\bar{a}+\\bar{u}"
  | .error _ => false

#guard (LeanPrintVerso.Prose.render
  (Json.mkObj [("ū", toJson "\\bar{u}")]) "Let $ū$ be fixed.").asString.contains
    "$\\bar{u}$"

end EditorialDocument
