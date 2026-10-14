import LeanPrint.ClassicalAnalysis
import LeanPrint.Export

open Lean Meta Elab Command Term MeasureTheory

elab "#classical_render " t:term " contains " needle:str : command => do
  let text ← runTermElabM fun _ => do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    LeanTeX.run_latexPP (← instantiateMVars e) {}
  unless (text.splitOn needle.getString).length > 1 do
    throwError "Expected {needle.getString} in {text}"

section
variable (f : ℂ → ℂ) (a : ℂ) (A : ℂ →L[ℝ] ℂ) (B : ℂ →L[ℂ] ℂ)

-- The scalar field is part of a derivative assertion, particularly on a complex
-- domain, which also admits real Fréchet derivatives.
#classical_render (HasDerivAt f a 0) contains r"over }\mathbb C"
#classical_render (HasFDerivAt f A 0) contains r"over }\mathbb R"
#classical_render (HasFDerivAt f B 0) contains r"over }\mathbb C"
end

section
variable (g : ℝ → ℝ) (μ : Measure ℝ) (s : Set ℝ) (z : ℝ)

-- Bounds are oriented; additive integrands retain their scope.
#classical_render (∫ x in (2 : ℝ)..1, x + 1) contains r"\int_{2}^{1}"
#classical_render (∫ x in (2 : ℝ)..1, x + 1) contains r"\bigl[x + 1\bigr]"
#classical_render (∫ x in (2 : ℝ)..1, x + 1) contains r"\mathrm dx"
#classical_render (∫ x in (2 : ℝ)..1, g x ∂μ) contains r"\mathrm d\mu(x)"
#classical_render ((∫ x in (2 : ℝ)..1, g x) ^ 2) contains r"\left(\int"

#classical_render (Function.support g) contains r"\ne0"
#classical_render (tsupport g) contains r"\operatorname{supp}"
#classical_render (derivWithin g s z) contains "s"
#classical_render (iteratedDerivWithin 2 g s z) contains "2"
#classical_render (Real.log (z + 1)) contains r"\log"
#classical_render (Nat.card ℝ) contains r"\operatorname{card}_0"
#classical_render (Set.ncard s) contains r"\operatorname{card}_0"
#classical_render (ProperSpace ℝ) contains "Closed balls"
#classical_render (Set.uIcc (2 : ℝ) 1) contains r"[\min(2,1),\max(2,1)]"
#classical_render (Set.uIcc s s) contains r"\inf"
#classical_render (s ∪ s) contains r"s\cup s"
#classical_render (IntervalIntegrable g μ 2 1) contains r"(\min(2,1),\max(2,1)]"
#classical_render (IntervalIntegrable g μ 2 1) contains r"with respect to }\mu"
#classical_render (ℝ ⊕ Bool) contains r"\sqcup"
#classical_render {x : ℝ // 0 ≤ x} contains r"\mid"
end
