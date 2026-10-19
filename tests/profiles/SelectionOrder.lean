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
  -- Whole-document context includes later global annotations. Captured
  -- selections below provide the independent negative control.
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
  unless (later.getObjValAs? Bool "hasNotation").toOption == some true &&
      (later.getObjValAs? String "nameTex").toOption == some "LATE" do
    throwError "document context omitted the later global annotation"
  let .ok type := later.getObjVal? "type" | throwError "missing pre-annotation declaration type"
  unless (type.getObjValAs? String "nameTex").toOption == some "z" do
    throwError "document context omitted the later parameter name: {type}"
  let some selected := (entries.getState (← getEnv)).find? (·.name == ``annotationLater)
    | throwError "missing original captured selection"
  let captured ← liftTermElabM <|
    prettySelectedDocument "Captured singleton" #[selected] #[``annotationLater]
  let .ok capturedDeclarations := captured.getObjValAs? (Array Json) "declarations"
    | throwError "captured export has no declaration array"
  unless capturedDeclarations.size == 1 do throwError "captured singleton changed its selection"
  let original := capturedDeclarations[0]!
  unless (original.getObjValAs? Bool "hasNotation").toOption == some false do
    throwError "later global notation leaked into a captured singleton"
  let .ok originalType := original.getObjVal? "type" | throwError "missing captured declaration type"
  unless (originalType.getObjValAs? String "nameTex").toOption == some "x" do
    throwError "later parameter name leaked into a captured singleton"
  let explicitContext := captureDocumentPresentationContext (← getEnv)
  let contextual ← liftTermElabM <|
    prettySelectedDocument "Contextual singleton" #[selected] #[``annotationLater] (some explicitContext)
  let .ok contextualDeclarations := contextual.getObjValAs? (Array Json) "declarations"
    | throwError "contextual export has no declaration array"
  let contextualLater := contextualDeclarations[0]!
  let .ok contextualType := contextualLater.getObjVal? "type" | throwError "missing contextual type"
  unless (contextualLater.getObjValAs? String "nameTex").toOption == some "LATE" &&
      (contextualType.getObjValAs? String "nameTex").toOption == some "z" do
    throwError "an explicit document context depends on batch versus singleton selection"
