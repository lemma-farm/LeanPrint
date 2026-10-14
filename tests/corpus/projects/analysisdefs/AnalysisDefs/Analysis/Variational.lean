import Mathlib.Analysis.Normed.Operator.Basic

/-! Variational inequalities for actual test functionals and admissible states.
Equations use ordinary functional equality; minimization uses `IsMinOn`. -/

set_option autoImplicit false

namespace AnalysisDefs.Analysis.Variational

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A feasible state satisfies a variational inequality when its residual is
nonnegative on every admissible displacement. The operator may be nonlinear in
the state, but its value is a continuous linear functional on variations.
No convexity, coercivity, or connection with an energy is asserted here. -/
def solutions (K : Set V) (A : V → V →L[ℝ] ℝ)
    (ℓ : V →L[ℝ] ℝ) : Set V :=
  {u | u ∈ K ∧ ∀ v ∈ K, ℓ (v - u) ≤ A u (v - u)}

/-- The admissible solutions of a variational inequality. -/
scoped notation "VI(" K ", " A ", " ℓ ")" => solutions K A ℓ

end AnalysisDefs.Analysis.Variational
