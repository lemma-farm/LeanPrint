import AnalysisDefs.Analysis.HolderDifferentiability
import AnalysisDefs.Analysis.Local
import AnalysisDefs.Analysis.Representative

/-! Direct composition of open-region regularity, a.e. representatives and
neighborhood localization. These statement fixtures assert no existence result. -/
set_option autoImplicit false

namespace AnalysisDefsTests.Regularity

open AnalysisDefs.Analysis
open scoped NNReal

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace E]
  (k : ℕ) (α : ℝ≥0) (μ : MeasureTheory.Measure E) (f : E → F) (x₀ : E)

/-- One C^{k,α} representative on one neighborhood of x₀. -/
def holderDifferentiableRepresentativeNear : Prop :=
  Near x₀ (HasAERepOn μ (CkAlphaOn k α)) f

/-- One continuously differentiable representative whose first differential is
Lipschitz on the same neighborhood of x₀. -/
def differentiableLipschitzRepresentativeNear : Prop :=
  Near x₀ (HasAERepOn μ (CkAlphaOn 1 1)) f

-- The generic composition unfolds to a common neighborhood, representative,
-- and Hölder constant. These checks require only definitional equality.
#check (rfl : Near x₀ (HasAERepOn μ (CkAlphaOn k α)) f =
  (∃ U : TopologicalSpace.Opens E, x₀ ∈ U ∧
    ∃ g : E → F, g =ᵐ[μ.restrict (U : Set E)] f ∧
      ContDiffOn ℝ k g (U : Set E) ∧
        ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDeriv ℝ k g) (U : Set E)))

#check (rfl : Near x₀ (HasAERepOn μ (CkAlphaOn 1 1)) f =
  (∃ U : TopologicalSpace.Opens E, x₀ ∈ U ∧
    ∃ g : E → F, g =ᵐ[μ.restrict (U : Set E)] f ∧
      ContDiffOn ℝ 1 g (U : Set E) ∧
        ∃ C : ℝ≥0, HolderOnWith C 1 (iteratedFDeriv ℝ 1 g) (U : Set E)))

end AnalysisDefsTests.Regularity
