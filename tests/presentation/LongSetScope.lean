import LeanPrint.Compile
import LeanPrint.Core.Decode
import LeanPrint.Presentation

/-! SOL-01: actual long Set.ofPred selection through exporter, bridge and validator. -/
namespace LongSetScope
open Lean LeanPrint.Core

@[tex "A long set with scoped witnesses"]
def longSet (a b : ℝ) : Set ℝ :=
  {x | a ≤ x ∧ x ≤ b ∧
    ∀ ε : ℝ, 0 < ε → ∃ y : ℝ,
      x < y ∧ y < x + ε ∧ a < y + ε ∧ y < b + ε ∧
      x * x ≤ y * y + ε ∧ x + a ≤ y + a + ε}

private partial def references : Logical → Array BinderId
  | .formula f => f.references
  | .scope _ _ body | .letBindings _ body => references body
  | .assumption _ _ premises body => premises.flatMap references ++ references body
  | .group _ _ children => children.flatMap references

private def audit (raw : Json) : Except String Json := do
  let declarations ← raw.getObjValAs? (Array Json) "declarations"
  let some entry := declarations.find? (fun d =>
      (d.getObjValAs? String "name").toOption == some "LongSetScope.longSet")
    | throw "Actual exporter omitted the selected long set"
  let definition ← entry.getObjVal? "definition"
  let rawPresentation ← definition.getObjVal? "presentation"
  unless (← rawPresentation.getObjValAs? String "kind") == "scope" do
    throw "Fixture did not exercise the long Set.ofPred scope branch"
  let actualId ← rawPresentation.getObjValAs? String "id"
  unless !actualId.isEmpty do throw "Exporter omitted the actual set binder identity"
  let document ← LeanPrint.Bridge.Legacy.anyDocument raw
  validate document
  let planned := plan document
  validatePlannedDocument planned
  let _ ← decodePlan planned.toJson
  let some declaration := (planned.blocks.flatMap PlannedBlock.declarations).find?
      (·.original.id == "LongSetScope.longSet")
    | throw "Typed plan omitted the selected long set"
  let some definition := declaration.original.definition | throw "Missing typed definition"
  let some (.scope header bindings body) := definition.presentation
    | throw "Bridge lost the canonical set scope"
  unless header.label == "Consists of" && bindings.size == 1 && bindings[0]!.id == actualId do
    throw "Bridge changed the source-generated scope binder"
  unless (references body).contains actualId do
    throw "Fixture has no actual body occurrence of its set binder"
  let .scope "Consists of" false shown _ _ _ _ := declaration.displayBody
    | throw "Planner ignored the supplied non-propositional presentation"
  unless shown.size == 1 && shown[0]!.id == actualId && declaration.equation.isNone do
    throw "Chosen presentation changed its binder or introduced an equation fallback"
  let surrounding := declaration.original.context.map (·.id)
  validateLogical (.scope header bindings body) surrounding
  -- A missing introduction must fail with the original exported occurrences intact.
  let broken := .scope header (bindings.map fun b => {b with id := "", sources := #[]}) body
  unless (validateLogical broken surrounding).toOption.isNone do
    throw "Negative control accepted a missing source-generated binder"
  let some source := declaration.original.source | throw "Missing literal fixture source"
  validateSource source
  unless source.text.contains "{x |" do throw "Literal source no longer describes the selected comprehension"
  return Json.mkObj [
    ("declaration", toJson declaration.original.id), ("actualBinderId", toJson actualId),
    ("label", toJson header.label), ("bodyUsesActualBinder", toJson true),
    ("suppliedPresentationSelected", toJson true),
    ("missingBinderRejected", toJson true), ("exportBridgeValidatePassed", toJson true),
    ("canonicalDecodePassed", toJson true), ("source", toJson source)]

open Lean Elab Command in
run_cmd do
  let raw ← LeanPrint.prettyDocument "Long set scope regression"
  let result ← match audit raw with
    | .ok value => pure value
    | .error message => throwError "Long set scope regression: {message}"
  liftIO <| IO.FS.writeFile "output/acceptance/long-set-scope.json" (result.compress ++ "\n")

end LongSetScope
