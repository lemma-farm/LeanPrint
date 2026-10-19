import LeanPrint.Core.Plan

/-! A versioned browser display packet, separate from the canonical evidence plan.
The canonical plan is validated before any information is omitted. -/
namespace LeanPrint.Core
open Lean

private def arrayField (value : Json) (key : String) : Array Json :=
  ((value.getObjVal? key).bind Json.getArr?).toOption.getD #[]

private partial def projectPresentation : Json → Json
  | .arr values => .arr (values.map projectPresentation)
  | .obj fields => Id.run do
    let value := Json.obj fields
    let original := (value.getObjVal? "logicalEvidence").toOption
    let binding := (value.getObjVal? "originalBinding").toOption
    let mut projected := fields.toList.filterMap fun (key, child) =>
      if key == "evidence" || key == "logicalEvidence" || key == "originalBinding" ||
          (key == "body" && original.isSome) then none
      else some (key, projectPresentation child)
    if let some binding := binding then
      let ids := #[((binding.getObjVal? "id").toOption.getD .null)] ++
        (arrayField binding "sources").map (fun source => (source.getObjVal? "id").toOption.getD .null)
      let ids := ids.foldl (fun ids id => match id with
        | .str s => if s.isEmpty || ids.contains id then ids else ids.push id
        | _ => ids) (#[] : Array Json)
      projected := projected ++ [("bindingIds", .arr ids)]
    if let some original := original then
      let fields := arrayField original "fields" ++
        (arrayField original "parents").flatMap (arrayField · "fields")
      let ids := fields.filterMap fun field =>
        match (field.getObjVal? "binderId").toOption with
        | some (.str id) => some (.str id)
        | _ => none
      projected := projected ++ [("fieldBindingIds", .arr ids),
        ("projectionRelationship", projectPresentation ((original.getObjVal? "relationship").toOption.getD .null))]
    return Json.mkObj projected
  | value => value

/-- This packet is for rendering only. Keep the canonical plan and evidence for
verification; the browser packet cannot replace them at a canonical ingress. -/
def PlannedDocument.presentationJson (plan : PlannedDocument) : Except String Json := do
  validatePlannedDocument plan
  let .obj fields := projectPresentation (toJson plan) | throw "Expected a planned document"
  return Json.mkObj (fields.toList ++ [("format", Lean.toJson "leanprint-presentation"),
    ("presentationVersion", Lean.toJson (1 : Nat))])

end LeanPrint.Core
