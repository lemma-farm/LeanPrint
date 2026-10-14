import AnalysisDefsTargets.upstream

open Lean Elab Command

-- Importing reusable mathematics must not silently populate a document.
run_cmd do
  unless (LeanPrint.entries.getState (← getEnv)).isEmpty do
    throwError "Upstream import added document entries"

#render AnalysisDefs.Geometry.openCube as "Open cubes"
#render AnalysisDefs.Analysis.scalarTestNegativeSobolevSize as "Scalar-test negative Sobolev size"

run_cmd do
  let entries := LeanPrint.localEntries.getState (← getEnv)
  unless entries.map (·.name) == #[``AnalysisDefs.Geometry.openCube,
      ``AnalysisDefs.Analysis.scalarTestNegativeSobolevSize] do
    throwError "Explicit rendering changed the selected declarations or their order"

-- A single displayed chain is the entire conjunction, not a one-item list.
run_cmd do
  let atom := Json.mkObj [("kind", toJson "presentation"), ("tex", toJson "a ≤ b ≤ c")]
  let source := Json.mkObj [("kind", toJson "app"), ("layout", toJson "sequence"),
    ("label", toJson "All hold"), ("sequenceItems", toJson #[atom])]
  let expected := Json.mkObj [("kind", toJson "formula"), ("expr", atom)]
  unless LeanPrint.Document.logicalTree source == expected do
    throwError "A singleton conjunction retained its list wrapper"
