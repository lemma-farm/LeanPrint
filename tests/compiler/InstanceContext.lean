import LeanPrint.Export

open Lean Elab Command LeanPrint

/- A delayed document export must use the instance environment at selection.
The two operations share a carrier, so an explicitly different dictionary must
remain distinguishable even when a scoped instance was captured. -/
structure ContextBox (α : Type) where
  value : α

namespace ContextOperation
scoped instance {α : Type} : HAdd (ContextBox α) (ContextBox α) (ContextBox α) :=
  ⟨fun x _ => x⟩
end ContextOperation

@[instance_reducible] def otherContextAddition {α : Type} : HAdd (ContextBox α) (ContextBox α) (ContextBox α) :=
  ⟨fun _ y => y⟩

section
open scoped ContextOperation
@[tex] def selectedAddition {α : Type} (x y : ContextBox α) : ContextBox α := x + y
@[tex] def explicitAddition {α : Type} (x y : ContextBox α) : ContextBox α :=
  @HAdd.hAdd _ _ _ otherContextAddition x y
end

run_cmd do
  let document ← prettyDocument "Captured instance context"
  let .ok declarations := document.getObjValAs? (Array Json) "declarations"
    | throwError "Missing declarations"
  unless declarations.size == 2 do throwError "Expected both selected declarations"
  for declaration in declarations do
    let .ok name := declaration.getObjValAs? String "name" | throwError "Missing name"
    let .ok definition := declaration.getObjVal? "definition" | throwError "Missing definition"
    let rendered := definition.compress
    if name == "selectedAddition" then
      if rendered.contains "LeanCode" then
        throwError "Selected scoped dictionary became a fallback after scope exit: {definition}"
    else if name == "explicitAddition" then
      unless rendered.contains "otherContextAddition" && rendered.contains "LeanCode" do
        throwError "Explicit alternative dictionary was hidden: {definition}"
    else throwError "Unexpected declaration {name}"
