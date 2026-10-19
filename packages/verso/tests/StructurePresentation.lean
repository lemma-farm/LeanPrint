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
  unless tex.contains "\\PrintRow{Extends}{\\(Parent\\)}" &&
      tex.contains "\\PrintLogicRow{with old fields}{\\((x)\\)}" &&
      tex.contains "\\PrintLogicRow{New fields}{}" &&
      !tex.contains "\\PrintWithMarginLabel{New fields}{" &&
      !tex.contains "\\PrintLogicRow{Extends}" && !tex.contains "\\PrintRow{with old fields}" &&
      !tex.contains "\\PrintInheritedLabel" do
    throw <| IO.userError "Old and new field introductions must remain in the mathematical prose"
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
  let receiverJson ← IO.ofExcept <| Json.parse
    (← IO.FS.readFile "tests/contract/valid-v6-parent-receiver.json")
  let receiverPlan ← IO.ofExcept <| decodePlan receiverJson
  let receiverRendered ← IO.ofExcept <| LeanPrintVerso.TeXBody.renderWithTrace receiverPlan
  unless receiverRendered.asString.contains "\\PrintRow{Extends}{\\(Parent\\)\\enspace \\PrintLogicLabel{as}\\enspace \\(data\\)" &&
      receiverRendered.trace.any (fun event =>
        (event.getObjValAs? String "path").toOption == some "block/0/declaration/parent/0/receiver" &&
        (event.getObjValAs? String "tex").toOption == some "data") do
    throw <| IO.userError "Native Verso lost the authored parent receiver or its formula trace"
  let receiverGeneric := LeanPrintVerso.Generic.declarationBlocksWith
    (g := Verso.Genre.Manual) (fun f => .text f.tex) (fun f => .para #[.text f.tex])
    (receiverPlan.blocks.flatMap PlannedBlock.declarations)[0]!
  unless receiverGeneric.any (fun
      | .para inlines => inlines.any (fun | .text " as " => true | _ => false) &&
        inlines.any (fun | .text "data" => true | _ => false)
      | _ => false) do
    throw <| IO.userError "Generic Verso lost the authored parent receiver"
  let genericContinuation (continuation : String) (body : PlannedLogical) :=
    LeanPrintVerso.Generic.logicalBlocksWith (g := Verso.Genre.Manual)
      (fun f => .text f.tex) (fun f => .para #[.text f.tex])
      (.scope "Consists of" false #[] continuation body false false)
  let conditions := PlannedLogical.group .sequence "" #[.formula {tex := "P"}, .formula {tex := "Q"}]
  unless (genericContinuation "such that the following hold" conditions).any (fun
      | .para #[.text "such that the following hold:"] => true | _ => false) do
    throw <| IO.userError "Generic Verso lost the scope-to-sequence terminal colon"
  unless (genericContinuation "such that" (.formula {tex := "P"})).any (fun
      | .para #[.text "such that"] => true | _ => false) do
    throw <| IO.userError "Generic Verso punctuated a compact formula continuation as a list"
  unless !(genericContinuation "" (.group .sequence "Both separately" #[
      .formula {tex := "P"}, .formula {tex := "Q"}])).any (fun
      | .para #[.text ":"] => true | _ => false) do
    throw <| IO.userError "Generic Verso invented a continuation before a separately labelled group"
  IO.println "Native parent references: plain parent summary, own fields and selected trace pass"
