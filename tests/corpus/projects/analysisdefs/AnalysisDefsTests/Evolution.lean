import AnalysisDefs.Analysis.SpaceTime

/-! Formula-first clients across different evolution equations. These definitions
state regularity and equation conditions; they assert no solutions exist. -/
set_option autoImplicit false
namespace AnalysisDefsTests.Evolution
open AnalysisDefs
open scoped AnalysisDefs.SpaceTime

/-- Normalized forced wave equation in arbitrary spatial dimension, with an explicit
classical regularity hypothesis in product coordinates. -/
structure classicalWaveOn {d : ℕ} (Q : SpaceTimeDomain d)
    (u f : SpaceTime d → ℝ) : Prop where
  regularity : ContDiffOn ℝ 2 u Q
  equation : ∀ z ∈ Q, ∂ₜ (∂ₜ u) z = Δₓ u z + f z

/-- A normalized reaction-diffusion system with independent state dimension. This client
uses the same sliced operators for a vector-valued field. -/
structure classicalReactionDiffusionOn {d m : ℕ} (Q : SpaceTimeDomain d)
    (R : Space m → Space m) (u : SpaceTime d → Space m) : Prop where
  regularity : ContDiffOn ℝ 2 u Q
  equation : ∀ z ∈ Q, ∂ₜ u z = Δₓ u z + R (u z)

end AnalysisDefsTests.Evolution
