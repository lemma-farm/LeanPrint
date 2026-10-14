import LeanPrint.Export
import LeanPrint.Presentation

open Lean Elab Command

namespace ParentAlias

structure Base where
  item : Nat

structure Default extends Base where
  extra : Nat

structure Explicit extends Base where
  extra : Nat

attribute [tex_name "data"] Explicit.toBase

end ParentAlias

#render ParentAlias.Default as "Generated parent tuple"
#render ParentAlias.Explicit as "Authored parent name"

run_cmd do
  let document ← LeanPrint.prettyDocument "Parent alias precedence"
  let .ok declarations := document.getObjValAs? (Array Json) "declarations"
    | throwError "Missing captured declarations"
  if declarations.size != 2 then
    throwError "Expected exactly two parent presentation cases"
  let .ok defaultFields := declarations[0]!.getObjValAs? (Array Json) "fields"
    | throwError "Missing default parent field"
  let .ok explicitFields := declarations[1]!.getObjValAs? (Array Json) "fields"
    | throwError "Missing authored parent field"
  let defaultName := (defaultFields[0]!.getObjValAs? String "nameTex").toOption.getD ""
  let explicitName := (explicitFields[0]!.getObjValAs? String "nameTex").toOption.getD ""
  if defaultName.isEmpty || defaultName == "data" then
    throwError "Unannotated parent projection lost its generated tuple: {defaultName}"
  if explicitName != "data" then
    throwError "Authored parent projection alias was overwritten: {explicitName}"
  let .ok explicitParents := declarations[1]!.getObjValAs? (Array Json) "parents"
    | throwError "Missing explicit parent data"
  let components := (explicitParents[0]!.getObjValAs? String "componentsTex").toOption.getD ""
  if components.isEmpty || components == "data" then
    throwError "Authored name replaced the structural component tuple: {components}"
