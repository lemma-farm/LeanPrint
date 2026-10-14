import LeanPrint.Export
import LeanPrint.Presentation

open Lean LeanPrint Elab Command

/- Sibling metadata belongs to the complete declaration command, independent of
attribute list order. These assertions inspect the exported presentation rather
than accepting the captured registry itself as the expected output. -/
@[tex "Selection first", tex_name "R" names := (x := "u")]
theorem selectionFirst (x : Nat) : x = x := rfl

@[tex_name "R" names := (x := "u"), tex "Metadata first"]
theorem metadataFirst (x : Nat) : x = x := rfl

@[tex "Before later annotation"]
theorem annotationLater (x : Nat) : x = x := rfl

attribute [tex_name "LATE" names := (x := "z")] annotationLater

run_cmd do
  -- Prove the later command actually ran, so absence in the old selection is
  -- snapshot isolation rather than a failed annotation registration.
  unless (← liftCoreM <| declarationParameterNames ``annotationLater) == #[(0, "z")] do
    throwError "later annotation command did not register its alias"
  let document ← prettyDocument "Attribute order regression"
  let .ok declarations := document.getObjValAs? (Array Json) "declarations"
    | throwError "export has no declaration array"
  unless declarations.size == 3 do throwError "expected exactly three selected declarations"
  for name in [``selectionFirst, ``metadataFirst] do
    let some entry := declarations.find? fun entry =>
      (entry.getObjValAs? String "name").toOption == some name.toString
      | throwError "missing selected declaration {name}"
    unless (entry.getObjValAs? String "nameTex").toOption == some "R" do
      throwError "sibling displayed name depends on attribute order: {entry}"
    let .ok type := entry.getObjVal? "type" | throwError "missing rendered declaration type"
    unless (type.getObjValAs? String "nameTex").toOption == some "u" do
      throwError "sibling parameter alias depends on attribute order: {type}"
  let some later := declarations.find? fun entry =>
    (entry.getObjValAs? String "name").toOption == some "annotationLater"
    | throwError "missing pre-annotation selection"
  unless (later.getObjValAs? Bool "hasNotation").toOption == some false do
    throwError "later command retroactively changed the selected displayed name"
  let .ok type := later.getObjVal? "type" | throwError "missing pre-annotation declaration type"
  unless (type.getObjValAs? String "nameTex").toOption == some "x" do
    throwError "later command retroactively changed the selected parameter name: {type}"
