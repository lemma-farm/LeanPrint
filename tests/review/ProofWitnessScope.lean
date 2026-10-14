import LeanPrint.Compile
import LeanPrint.Core.Decode
import LeanPrint.Presentation

/-! A named proof witness used by a later expression remains an introduction. -/
namespace ProofWitnessScope
open Lean LeanPrint.Core
open scoped ContDiff

@[tex_name "W"]
def witnessValue (c : ℝ → ℝ) (_hc : ContDiffOn ℝ 0 c Set.univ) : ℝ := c 0

@[tex "Named smoothness witness"]
theorem namedWitness :
    ∃ c : ℝ → ℝ, ∃ hc : ContDiffOn ℝ ∞ c Set.univ,
      witnessValue c (hc.of_le (by simp)) = 0 := by
  exact ⟨fun _ => 0, contDiffOn_const, rfl⟩

private partial def references : Logical → Array BinderId
  | .formula f => f.references
  | .scope _ _ body | .letBindings _ body => references body
  | .assumption _ _ premises body => premises.flatMap references ++ references body
  | .group _ _ children => children.flatMap references

private partial def witnessBinding : Logical → Option Binding
  | .scope _ bindings body | .letBindings bindings body =>
    (bindings.find? (·.name == "hc")).orElse fun _ => witnessBinding body
  | .assumption _ bindings _ body =>
    (bindings.find? (·.name == "hc")).orElse fun _ => witnessBinding body
  | .group _ _ children => (children.toList.filterMap witnessBinding).head?
  | .formula _ => none

private partial def plannedWitness : PlannedLogical → Option PlannedBinding
  | .scope _ _ bindings _ body _ _ | .letBindings _ bindings body =>
    (bindings.find? (·.originalBinding.name == "hc")).orElse fun _ => plannedWitness body
  | .assumption _ bindings _ _ body =>
    (bindings.find? (·.originalBinding.name == "hc")).orElse fun _ => plannedWitness body
  | .group _ _ children => (children.toList.filterMap plannedWitness).head?
  | .formula _ => none

private partial def removeWitness (id : BinderId) : Logical → Logical
  | .scope header bindings body =>
    .scope header (bindings.filter (·.id != id)) (removeWitness id body)
  | other => other

private def retainsIntroduction (source : Binding) (shown : PlannedBinding) : Bool :=
  shown.id == source.id && shown.tex == source.display.tex &&
  shown.formula.tex == source.display.tex && shown.tex != source.type.tex &&
  shown.formula.references == source.display.references &&
  shown.isProp && shown.role == "hypothesis"

private def audit (raw : Json) : Except String Json := do
  let document ← LeanPrint.Bridge.Legacy.anyDocument raw
  validate document
  let planned := plan document
  validatePlannedDocument planned
  let decoded ← decodePlan planned.toJson
  let some declaration := (decoded.blocks.flatMap PlannedBlock.declarations).find?
      (·.original.id == "ProofWitnessScope.namedWitness")
    | throw "Actual exporter omitted the selected witness theorem"
  let some binding := witnessBinding declaration.original.body
    | throw "Actual exported theorem has no hc witness binding"
  unless !binding.id.isEmpty && (references declaration.original.body).contains binding.id do
    throw "Fixture does not retain the actual downstream proof dependency"
  let some shown := plannedWitness declaration.displayBody
    | throw "Plan omitted the proof witness introduction"
  unless retainsIntroduction binding shown do
    throw "Plan lost the proof witness name, identity, or introduction presentation"
  unless !(retainsIntroduction binding {shown with tex := binding.type.tex, formula := binding.type}) do
    throw "Negative control accepted type-only proof witness display"
  unless (validateLogical (removeWitness binding.id declaration.original.body)).toOption.isNone do
    throw "Negative control accepted downstream proof references without their binder"
  let some source := declaration.original.source | throw "Missing literal fixture source"
  validateSource source
  unless source.text.contains "hc.of_le" do throw "Source lacks the dependent witness use"
  return Json.mkObj [
    ("declaration", toJson declaration.original.id), ("actualBinderId", toJson binding.id),
    ("authoredBindingTex", toJson binding.display.tex), ("plannedBindingTex", toJson shown.tex),
    ("downstreamProofReference", toJson true), ("typeOnlyDisplayRejected", toJson true),
    ("missingBinderRejected", toJson true), ("canonicalDecodePassed", toJson true),
    ("source", toJson source)]

open Lean Elab Command in
run_cmd do
  let raw ← LeanPrint.prettyDocument "Proof witness scope regression"
  let result ← match audit raw with
    | .ok value => pure value
    | .error message => throwError "Proof witness scope regression: {message}"
  liftIO <| IO.FS.writeFile "output/acceptance/proof-witness-scope.json" (result.compress ++ "\n")

end ProofWitnessScope
