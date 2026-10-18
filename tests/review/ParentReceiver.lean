import LeanPrint.Compile
import LeanPrint.Core.Decode
import LeanPrint.Presentation

open Lean LeanPrint LeanPrint.Compiler

namespace ParentReceiver

@[tex_name "D"] structure Data where
  value : Nat

@[tex_name "P"] def valid (_ : Data) : Prop := True

@[tex "Named parent"] structure Named extends Data where
  condition : valid toData

attribute [tex_name "data"] Named.toData

@[tex "Unnamed parent"] structure Plain extends Data where
  condition : valid toData

run_elab do
  let result ← compileDeclarations #[
    {name := ``Named, occurrenceId := "parent/named"},
    {name := ``Plain, occurrenceId := "parent/plain"}]
  let named := result.declarations[0]!
  let parent := named.original.parents[0]!
  let some receiver := parent.receiver | throwError "Authored parent receiver was lost"
  let some field := named.original.fields.find? (·.name == "toData")
    | throwError "Original parent field was lost"
  let some binderId := field.binderId | throwError "Parent field has no telescope identity"
  unless receiver.tex == "data" && receiver.references == #[binderId] &&
      !receiver.fragments.isEmpty do
    throwError "Receiver lost its authored name or actual parent navigation identity: {receiver.tex}, {receiver.references}, expected {binderId}, {Lean.toJson receiver.fragments}"
  unless parent.components.any (·.tex == "(value)") &&
      parent.fields.size == 1 && named.parents[0]!.fields.isEmpty do
    throwError "Receiver replaced component evidence or duplicated inherited fields"
  unless named.original.source.any (·.text.contains "condition : valid toData") do
    throwError "Authored structure source was lost"
  let some condition := named.original.fields.find? (·.name == "condition")
    | throwError "Additional condition was lost"
  let .formula conditionFormula := condition.type
    | throwError "Expected a formula for the additional condition"
  unless conditionFormula.tex.contains "data" && conditionFormula.references.contains binderId do
    throwError "Additional condition no longer refers to the parent receiver"
  if result.declarations[1]!.original.parents[0]!.receiver.isSome then
    throwError "Unnamed parent acquired an invented alias"
  unless (← ofExcept <| Core.decodePlan result.toJson).toJson == result.toJson do
    throwError "Canonical decoding lost receiver/source/navigation evidence"
  IO.FS.createDirAll "output/acceptance"
  IO.FS.writeFile "output/acceptance/parent-receiver.json" result.toJson.pretty

end ParentReceiver
