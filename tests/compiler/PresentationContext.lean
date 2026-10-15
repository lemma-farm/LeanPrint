import LeanPrint.Compile
import LeanPrint.Mathematics

open Lean Elab Command Term LeanPrint LeanPrint.Compiler

namespace PresentationContextTest

-- The reported regression: selecting the definition must not silently change
-- the theorem's fragments, references, or generated fallback evidence.
def plainValue : Nat := 42
theorem usesValue : plainValue = plainValue := rfl

-- The compatibility bridge records array positions in its legacy origin
-- descriptions. Those document coordinates move when requests are reordered;
-- authored source ranges, references and generated fallback evidence do not.
private partial def withoutLegacyCoordinates : Json → Json
  | .obj fields => Json.mkObj <| fields.toList.map fun (key, value) =>
    (key, if key == "legacy" then toJson "legacy extraction" else withoutLegacyCoordinates value)
  | .arr values => .arr (values.map withoutLegacyCoordinates)
  | value => value

private def assertShapes (context : Option PresentationContext) (fallback : Bool) :
    TermElabM Core.Declaration := do
  let theoremRequest : DeclarationRequest := { name := ``usesValue, occurrenceId := "theorem" }
  let valueRequest : DeclarationRequest := { name := ``plainValue, occurrenceId := "value" }
  let singleton ← compileDeclaration theoremRequest (context := context)
  let expected := singleton.declaration.original
  unless singleton.compilation.planned.coverage.fallback.size == (if fallback then 1 else 0) do
    throwError "Wrong independently expected fallback classification for singleton: expected {fallback}; got {singleton.compilation.planned.coverage.fallback.size}; body {toJson singleton.declaration.original.body}"
  unless singleton.compilation.planned.diagnostics.any (·.code == "presentation.fallback") == fallback do
    throwError "Wrong independently expected fallback diagnostic for singleton"
  let body := (toJson expected.body).compress
  unless body.contains "plainValue" do throwError "The referenced declaration identity was lost"
  unless body.contains "LeanCode" == fallback do
    throwError "Expected fallback text and mathematical text were not distinguished"
  for requests in #[#[theoremRequest], #[valueRequest, theoremRequest],
      #[theoremRequest, valueRequest],
      #[theoremRequest, valueRequest, { theoremRequest with occurrenceId := "again" }]] do
    let snapshot ← capture requests (context := context)
    let result ← compile snapshot
    unless result.planned.coverage.accountingComplete && result.declarations.size == requests.size do
      throwError "Selection accounting changed"
    for declaration in result.declarations do
      if declaration.original.id != (``usesValue).toString then continue
      let normalized := { declaration.original with selectionKey := expected.selectionKey }
      unless withoutLegacyCoordinates (toJson normalized) == withoutLegacyCoordinates (toJson expected) do
        throwError "Presentation depends on selection size, order, or repetition"
      let reported := result.planned.coverage.fallback.any
        (·.selectionKey == declaration.original.selectionKey)
      let diagnosed := result.planned.diagnostics.any fun diagnostic =>
        diagnostic.code == "presentation.fallback" && diagnostic.occurrenceKey == some declaration.occurrenceKey
      unless reported == fallback && diagnosed == fallback do
        throwError "Fallback coverage or diagnostics depend on selection"
  return expected

run_elab do
  -- The default is stable too: requesting a name does not expose it.
  let defaultResult ← assertShapes none true
  let emptyContext ← capturePresentationContext
  let emptyResult ← assertShapes (some emptyContext) true
  unless toJson defaultResult == toJson emptyResult do
    throwError "Default context differs from an explicitly empty vocabulary"
  -- A document host declares its vocabulary once and reuses it for subsets.
  let documentContext ← capturePresentationContext #[``plainValue, ``usesValue]
  let mathematicalResult ← assertShapes (some documentContext) false
  unless toJson emptyResult.body != toJson mathematicalResult.body do
    throwError "Explicit vocabulary negative control did not change presentation"
  let batch ← compileDeclarations #[
    { name := ``plainValue, occurrenceId := "value" },
    { name := ``usesValue, occurrenceId := "theorem" }] (context := some documentContext)
  unless batch.planned.coverage.fallback.isEmpty do
    throwError "Explicit document vocabulary should render both declarations mathematically"

run_elab do
  let context := capturePresentationContextFrom (← getEnv)
    ((← getOptions).setBool `LeanPrint.compact true) #[``plainValue]
  let result ← compileDeclaration { name := ``plainValue, occurrenceId := "options" }
    (context := some context)
  let some evidence := result.declaration.original.evidence
    | throwError "Context compilation lost printer evidence"
  let signatureKind := (evidence.getObjVal? "type").toOption.bind
    (fun value => (value.getObjValAs? String "kind").toOption)
  unless signatureKind == some "signature" && !(LeanPrint.compact.get (← getOptions)) do
    throwError "Context options were not restored or leaked into the host"

def scopedValue (n : Nat) : Nat := n + 1
theorem usesScoped : scopedValue 1 = scopedValue 1 := rfl

namespace Scoped
@[renders_as "SCOPED(#1)"]
scoped notation "contextScope(" x ")" => scopedValue x
end Scoped

-- Capture while a genuine scoped notation is active, then compile requests
-- after leaving the scope and adding a conflicting late printer.
elab "#check_reusable_context_scope" : command => do
  elabCommand (← `(command| section))
  elabCommand (← `(command| open scoped Scoped))
  let context ← liftCoreM <| capturePresentationContext #[``plainValue, ``scopedValue]
  let request : DeclarationRequest := { name := ``usesScoped, occurrenceId := "scoped" }
  let expected ← liftTermElabM <| compileDeclaration request (context := some context)
  let valueRequest : DeclarationRequest := { name := ``usesValue, occurrenceId := "value" }
  let expectedValue ← liftTermElabM <| compileDeclaration valueRequest (context := some context)
  unless (toJson expected.declaration.original.body).compress.contains "SCOPED" do
    throwError "Scoped notation positive control did not render"
  elabCommand (← `(command| end))
  let unscoped ← liftTermElabM <| compileDeclaration request
  if (toJson unscoped.declaration.original.body).compress.contains "SCOPED" then
    throwError "Scoped notation leaked outside its scope"
  elabCommand (← `(command| latex_pp_const_rule scopedValue :=
    pure (LeanTeX.LatexData.atomString "LATE")))
  elabCommand (← `(command| attribute [tex_name "LATE_VALUE"] plainValue))
  let current ← liftTermElabM <| compileDeclaration request
  unless (toJson current.declaration.original.body).compress.contains "LATE" do
    throwError "Late printer negative control did not render"
  let restored ← liftTermElabM <| compileDeclaration request (context := some context)
  unless restored.toJson == expected.toJson do
    throwError "Reusable context read later notation or printer state"
  let currentValue ← liftTermElabM <| compileDeclaration valueRequest
  unless (toJson currentValue.declaration.original.body).compress.contains "LATE_VALUE" do
    throwError "Late annotation negative control did not render"
  let restoredValue ← liftTermElabM <| compileDeclaration valueRequest (context := some context)
  unless restoredValue.toJson == expectedValue.toJson do
    throwError "Reusable context read later annotation state"

-- Legacy document entries retain their individual capture scopes, while the
-- exporter explicitly supplies the complete document vocabulary.
section
open scoped Scoped
#render usesScoped
end
#render usesValue
#render plainValue

elab "#check_batch_context_compatibility" : command => do
  let env ← getEnv
  let selection := localEntries.getState env
  let legacy ← prettyDocument "Context batch"
  let explicit ← liftTermElabM <| prettySelectedDocument "Context batch" selection
    (selection.map (·.name)) (some (captureDocumentPresentationContext env))
  unless legacy == explicit do throwError "Legacy batch vocabulary changed"
  let compiled ← ofExcept <| compileLegacyDocument legacy
  let some scopedDeclaration := compiled.declarations.find? (·.original.id == (``usesScoped).toString)
    | throwError "Scoped batch entry was lost"
  unless (toJson scopedDeclaration.original.body).compress.contains "SCOPED" do
    throwError "Batch entry lost its captured notation scope"
  let some value := compiled.declarations.find? (·.original.id == (``usesValue).toString)
    | throwError "Value theorem batch entry was lost"
  if (toJson value.original.body).compress.contains "LeanCode" then
    throwError "Batch document failed to expose its explicit vocabulary"

#check_batch_context_compatibility
#check_reusable_context_scope

end PresentationContextTest
