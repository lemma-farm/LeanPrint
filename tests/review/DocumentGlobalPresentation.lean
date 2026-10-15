import LeanPrint.Export
import LeanPrint.Mathematics

open Lean Elab Command Term LeanPrint

namespace DocumentGlobalPresentationTest

def decorated : Nat := 42
theorem usesDecorated : decorated = decorated := rfl

-- The checked selection predates the global annotation. A batch manuscript
-- uses its final global style; a frozen incremental selection remains stable.
#render usesDecorated
attribute [tex_name "LATE_GLOBAL_SYMBOL"] decorated

elab "#check_document_global_presentation" : command => do
  let env ← getEnv
  let selection := localEntries.getState env
  let names := selection.map (·.name)
  let frozen ← liftTermElabM <| prettySelectedDocument "Presentation" selection names
  let batch ← prettyDocument "Presentation"
  let explicit ← liftTermElabM <| prettySelectedDocument "Presentation" selection names
    (some (captureDocumentPresentationContext env))
  unless batch == explicit do
    throwError "Explicit document context differs from the batch export"
  if frozen.compress.contains "LATE_GLOBAL_SYMBOL" then
    throwError "A later global annotation leaked into a frozen selection"
  unless batch.compress.contains "LATE_GLOBAL_SYMBOL" do
    throwError "Batch export lost a later global annotation"

#check_document_global_presentation

end DocumentGlobalPresentationTest
