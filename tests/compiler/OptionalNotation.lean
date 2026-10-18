import LeanPrint.Compile
import LeanPrint.Core.Decode

/-! Optional notation rows must not replace definitions or structure fields. -/
namespace OptionalNotation
open Lean LeanPrint.Core

def plain (n : Nat) : Nat := n + 1
def plainProp (n : Nat) : Prop := n > 0
@[tex_name "F"] def named (n : Nat) : Nat := n + 1
@[tex_name "P"] def namedProp (n : Nat) : Prop := n > 0
structure Plain where
  value : Nat
@[tex_name "R"] structure Named where
  value : Nat

#render plain
#render plainProp
#render named
#render namedProp
#render Plain
#render Named

private def removeNotationFlags (raw : Json) : Except String Json := do
  let declarations ← raw.getObjValAs? (Array Json) "declarations"
  let declarations := declarations.map fun declaration =>
    match declaration with
    | .obj fields => Json.mkObj (fields.toList.filter (fun (key, _) => key != "hasNotation"))
    | other => other
  return raw.setObjVal! "declarations" (toJson declarations)

private def audit (raw : Json) : Except String Unit := do
  let current ← LeanPrint.Compiler.compileLegacyDocument raw
  let old ← LeanPrint.Compiler.compileLegacyDocument (← removeNotationFlags raw)
  let _ ← decodePlan current.planned.toJson
  for name in #["plain", "plainProp", "Plain", "named", "namedProp", "Named"] do
    let id := "OptionalNotation." ++ name
    let some declaration := current.declarations.find? (·.original.id == id)
      | throw s!"Missing selected declaration {id}"
    let some historical := old.declarations.find? (·.original.id == id)
      | throw s!"Missing historical declaration {id}"
    let annotated := #["named", "namedProp", "Named"].contains name
    unless declaration.original.signature.isSome == annotated &&
        declaration.introduction.signature.isSome == annotated do
      throw s!"Authored notation presence changed for {id}"
    unless historical.original.signature.isSome && historical.introduction.signature.isSome do
      throw s!"Missing historical flag changed prior behavior for {id}"
    unless declaration.original.definition.isSome == historical.original.definition.isSome &&
        toJson declaration.displayBody == toJson historical.displayBody &&
        toJson declaration.context == toJson historical.context &&
        declaration.fields.size == historical.fields.size do
      throw s!"Optional notation changed mathematical content for {id}"
    unless declaration.introduction.label == (if name == "namedProp" then "means:" else "") do
      throw s!"Misleading definition introduction for {id}"

open Lean Elab Command in
run_cmd do
  let raw ← LeanPrint.prettyDocument "Optional notation"
  match audit raw with
  | .ok () => pure ()
  | .error message => throwError "Optional notation regression: {message}"

end OptionalNotation
