import LeanPrint.Export
import LeanPrint.Bridge.Legacy
import LeanPrint.Core.Plan
import LeanPrint.Core.Validate

/-! In-process canonical plan export. The legacy commands remain available for
compatibility, while all document consumers can share the same checked plan. -/
namespace LeanPrint
open Lean Elab Command

def planJson (legacy : Json) : Except String Json := do
  let document ← Bridge.Legacy.anyDocument legacy
  Core.validate document
  let planned := Core.plan document
  Core.validatePlannedDocument planned
  unless planned.coverage.accountingComplete do
    throw "Presentation selection coverage is incomplete"
  return planned.toJson

def exportPlan (path title : String) (reference : Bool := false) : CommandElabM Unit := do
  let legacy ← if reference then referenceDocument title else prettyDocument title
  let output ← match planJson legacy with
    | .ok output => pure output
    | .error message => throwError "Cannot compile presentation plan: {message}"
  liftIO <| IO.FS.writeFile path (output.compress ++ "\n")

elab "#export_document " &"plan" path:str &"title" headingText:str : command =>
  exportPlan path.getString headingText.getString

elab "#export_document " &"plan" &"pretty" path:str &"title" headingText:str : command =>
  exportPlan path.getString headingText.getString

elab "#export_document " &"plan" &"reference" path:str &"title" headingText:str : command =>
  exportPlan path.getString headingText.getString true

end LeanPrint
