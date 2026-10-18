import LeanPrint.Core.Decode
import LeanPrintVerso.TeXBody
import LeanPrintVerso.Generic
import VersoManual.Basic

open Lean LeanPrint.Core

def main : IO Unit := do
  let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile "tests/contract/valid-v3-parent-reference.json")
  let planned ← IO.ofExcept <| decodePlan json
  let rendered ← IO.ofExcept <| LeanPrintVerso.TeXBody.renderWithTrace planned
  let tex := rendered.asString
  unless tex.contains "Parent" && tex.contains "(x)" && tex.contains "Q(x)" &&
      tex.contains "with old fields" && tex.contains "New fields" &&
      tex.contains "\\PrintFieldDescription{extra}{A condition added by the child.}" &&
      !tex.contains "Inherited fields" && !tex.contains "PrintInheritance" &&
      !tex.contains "unknown_condition" do
    throw <| IO.userError "Parent reference repeated inherited fields or lost its own fields"
  unless tex.contains "\\PrintLogicRow{Extends}{\\(Parent\\)\\allowbreak\\enspace \\PrintLogicLabel{with old fields}\\enspace \\((x)\\)}" &&
      tex.contains "\\PrintLogicRow{New fields}{}" &&
      !tex.contains "\\PrintRow{Extends}" && !tex.contains "\\PrintRow{with old fields}" &&
      !tex.contains "\\PrintInheritedLabel" do
    throw <| IO.userError "Parent summary and field labels must use ordinary body prose"
  let paths := rendered.trace.filterMap fun event => (event.getObjValAs? String "path").toOption
  unless paths.contains "block/0/declaration/parent/0/type" &&
      paths.contains "block/0/declaration/parent/0/components" &&
      !paths.any (·.contains "/parent/0/field/") do
    throw <| IO.userError "Parent reference trace does not describe the selected presentation"
  let generic := LeanPrintVerso.Generic.declarationBlocksWith
    (g := Verso.Genre.Manual) (fun f => .text f.tex) (fun f => .para #[.text f.tex])
    (planned.blocks.flatMap PlannedBlock.declarations)[0]!
  unless generic.any (fun | .para inlines => inlines.any (fun | .text "Extends " => true | _ => false) | _ => false) do
    throw <| IO.userError "Generic Verso lost the parent relationship"
  unless generic.any (fun
      | .para #[.text "extra: A condition added by the child."] => true | _ => false) do
    throw <| IO.userError "Generic Verso lost the ordinary field name/description introduction"
  IO.println "Native parent references: plain parent summary, own fields and selected trace pass"
