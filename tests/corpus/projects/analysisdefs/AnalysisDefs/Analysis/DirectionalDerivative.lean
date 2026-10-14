import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! Evaluation of the Fréchet differential in a prescribed direction. This is a
 total operator, with exactly `fderiv`'s convention at nondifferentiable points.
 It is not the line derivative, which can exist without Fréchet differentiability. -/

noncomputable section
namespace AnalysisDefs.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Fréchet differential of `f` applied to `v`, evaluated at `x`. -/
def directionalDerivative (v : E) (f : E → F) (x : E) : F :=
  fderiv ℝ f x v

scoped notation "D[" v "]" => directionalDerivative v

end AnalysisDefs.Analysis
