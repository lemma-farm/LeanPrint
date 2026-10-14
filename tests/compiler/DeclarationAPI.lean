import LeanPrint.Compile
import LeanPrint.Core.Decode

open Lean Elab Command Term LeanPrint LeanPrint.Compiler

namespace DeclarationAPI

@[tex_name "a"] def phase : Nat := 1

theorem selected : phase = phase := rfl

@[tex] theorem unrelated : True := True.intro

def unfamiliar : String := "unfamiliar_<&>"

-- Explicit selections ignore existing @[tex]/#render inventories. Two requests
-- of one kernel declaration retain two independent host identities.
run_elab do
  let before := localEntries.getState (← getEnv)
  let requests : Array DeclarationRequest := #[
    { name := ``selected, occurrenceId := "host/left", title := some "Left" },
    { name := ``selected, occurrenceId := "host/right", title := some "Right" }]
  let snapshot ← capture requests "Embedded pair"
  let result ← compile snapshot
  unless result.declarations.size == 2 &&
      result.planned.coverage.selected.size == 2 &&
      result.planned.coverage.accountingComplete do
    throwError "Explicit selection inventory changed"
  let some left := result.declaration? "host/left" | throwError "Left occurrence lost"
  let some right := result.declaration? "host/right" | throwError "Right occurrence lost"
  unless left.original.id == (``selected).toString do throwError "Wrong declaration selected"
  unless left.original.id == right.original.id && left.occurrenceKey != right.occurrenceKey &&
      left.original.selectionKey == "host/left" && right.original.selectionKey == "host/right" &&
      left.original.title == "Left" && right.original.title == "Right" do
    throwError "Host identity or repeated declaration identity changed"
  unless result.declarations.all (·.original.id != (``unrelated).toString) do
    throwError "An unrequested tagged declaration leaked into the selection"
  let some source := left.original.source | throwError "Literal local source was lost"
  unless source.text == "theorem selected : phase = phase := rfl" &&
      source.endByte - source.startByte == source.text.utf8ByteSize do
    throwError "Source bytes or ownership changed: {source.text}"
  let some owner := left.original.owner | throwError "Source ownership was lost"
  unless owner.declaration == some (``selected).toString && owner.file == some source.file do
    throwError "Literal source owner changed"
  unless (localEntries.getState (← getEnv)).size == before.size do
    throwError "Embedded compilation registered a batch document entry"
-- A real late annotation and printer rule must not change a saved environment.
elab "#check_snapshot_api" : command => do
  let snapshot ← liftCoreM <| capture #[{ name := ``selected, occurrenceId := "host/left" }]
  let expected ← liftTermElabM <| compile snapshot
  elabCommand (← `(command| attribute [tex_name "b"] phase))
  elabCommand (← `(command| latex_pp_const_rule phase := pure (LeanTeX.LatexData.atomString "LATE")))
  let restored ← liftTermElabM <| compile snapshot
  unless restored.toJson == expected.toJson do throwError "Snapshot read later presentation state"
  let current ← liftTermElabM <| compileDeclaration { name := ``selected, occurrenceId := "host/current" }
  let some old := restored.declaration? "host/left" | throwError "Saved occurrence missing"
  unless toJson current.declaration.original.body != toJson old.original.body do
    throwError "Late printer positive control did not change current output"

#check_snapshot_api

-- The single-declaration packet is a normal canonical plan with exactly one
-- top-level block, even when a document host supplies section metadata.
run_elab do
  let result ← compileDeclaration {
    name := ``selected, occurrenceId := "widget/1", sectionTitle := "Host section" }
  let packet := result.toJson
  let decoded ← ofExcept <| Core.decodePlan packet
  unless decoded.toJson == packet do throwError "Selected plan failed strict canonical decoding"
  unless (← packet.getObjValAs? Nat "schema" |> ofExcept) == 3 &&
      (← packet.getObjValAs? Nat "contractVersion" |> ofExcept) == 2 do
    throwError "Selected declaration changed the canonical wire contract"
  let blocks ← ofExcept <| (← ofExcept <| packet.getObjVal? "blocks").getArr?
  unless blocks.size == 1 &&
      (blocks[0]!.getObjValAs? String "kind").toOption == some "declaration" &&
      result.declaration.original.section == "Host section" do
    throwError "Selected declaration requires whole-document structure"
  let imported ← compileDeclaration { name := ``Nat.add_comm, occurrenceId := "imported" }
  unless imported.declaration.original.source.isNone &&
      imported.declaration.original.owner.any (·.moduleName == "Init.Data.Nat.Basic") do
    throwError "Imported ownership/source availability was invented or lost"
  let fallback ← compileDeclaration { name := ``unfamiliar, occurrenceId := "fallback" }
  unless fallback.compilation.planned.coverage.fallback.size == 1 &&
      fallback.compilation.planned.diagnostics.any (·.code == "presentation.fallback") do
    throwError "Generated Lean fallback lost shared coverage or diagnostics"

-- Options belong to the captured elaboration point, just like registries.
run_elab do
  let snapshot ← ofExcept <| captureFrom (← getEnv)
    ((← getOptions).setBool `LeanPrint.compact true)
    #[{ name := ``phase, occurrenceId := "compact" }]
  let result ← compile snapshot
  let some declaration := result.declaration? "compact" | throwError "Compact declaration missing"
  let some evidence := declaration.original.evidence | throwError "Compiler evidence missing"
  let kind := ((evidence.getObjVal? "type").toOption.bind
    (fun value => (value.getObjValAs? String "kind").toOption))
  unless kind == some "signature" do throwError "Compilation did not restore captured options"
  unless !(LeanPrint.compact.get (← getOptions)) do throwError "Captured options leaked to host"

-- Reject ambiguous identities and unknown/unsupported declarations before
-- attempting extraction. Empty selections still have complete accounting.
run_elab do
  let env ← getEnv
  let opts ← getOptions
  for requests in #[
      #[{name := ``selected, occurrenceId := ""}],
      #[{name := ``selected, occurrenceId := "same"}, {name := ``selected, occurrenceId := "same"}],
      #[{name := `DeclarationAPI.doesNotExist, occurrenceId := "missing"}],
      #[{name := ``Nat, occurrenceId := "unsupported"}]] do
    if (captureFrom env opts requests).isOk then
      throwError "Invalid declaration request was accepted"
  let empty ← compileDeclarations #[]
  unless empty.declarations.isEmpty && empty.planned.coverage.accountingComplete do
    throwError "Empty explicit selection was not accounted for"

-- The refactored batch exporter and typed compiler share the exact old ingress.
elab "#check_batch_api_parity" : command => do
  let env ← getEnv
  let selection := if curatedDocument.getState env then localEntries.getState env else entries.getState env
  let old ← prettyDocument "Batch parity"
  let explicit ← liftTermElabM <| prettySelectedDocument "Batch parity" selection (selection.map (·.name))
  unless old == explicit do throwError "Batch extraction changed after factoring explicit selection"
  let expected ← ofExcept <| planJson old
  let typed ← ofExcept <| compileLegacyDocument old
  unless typed.toJson == expected do throwError "Typed and batch plan paths diverged"

#check_batch_api_parity

end DeclarationAPI
