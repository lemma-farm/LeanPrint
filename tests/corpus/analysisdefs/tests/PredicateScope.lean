import LeanPrint.Mathematics
import LeanPrint.Export
open Lean Meta Elab Command MeasureTheory

@[tex "Scoped almost-everywhere conjunction"]
def scopedAE {X : Type} [MeasurableSpace X] (μ : Measure X)
    (P : X → Prop) (Q R : X → ℝ → Prop) : Prop :=
  ∀ᵐ x ∂μ, P x ∧ ∀ y : ℝ, Q x y ∧ R x y

elab "#check_predicate_scope" : command => do
  liftTermElabM do
    let ci ← getConstInfo ``scopedAE
    forallTelescope ci.type fun xs _ => do
      let value := ci.value!.beta xs
      let (j, _) ← ((LeanPrint.expression value).run {}).run {}
      let get (j : Json) (key : String) : TermElabM Json :=
        match j.getObjVal? key with | .ok v => pure v | .error e => throwError e
      unless (← get j "kind") == toJson "scope" do throwError "Expected a predicate scope: {j}"
      let body ← get j "body"
      unless (← get body "layout") == toJson "sequence" do throwError "Lost conjunction grouping: {body}"
      let .ok binding := j.getObjValAs? String "bindingTex" | throwError "Missing binding"
      unless (binding.splitOn "with respect to").length == 2 do throwError "Missing measure: {binding}"
      if (binding.splitOn "\\in \\mu").length > 1 then throwError "A measure is not a set: {binding}"

#check_predicate_scope
#export_document pretty "output/predicate-scope.json" title "Predicate scopes"
