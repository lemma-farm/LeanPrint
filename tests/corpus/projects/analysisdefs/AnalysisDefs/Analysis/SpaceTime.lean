import AnalysisDefs.Geometry.Domain
import AnalysisDefs.Analysis.Differential
import AnalysisDefs.Analysis.TestFunctions
import AnalysisDefs.Analysis.WeakDerivative
import Mathlib.Analysis.Distribution.Distribution

/-! Spatial weak derivatives on space-time. Ordinary smoothness and test functions
use the standard normed-space instances of the distinct SpaceTime carrier. -/
noncomputable section
set_option autoImplicit false
namespace AnalysisDefs.Analysis
open MeasureTheory

/-- The supplied spatial differential weakly differentiates each spatial slice
for almost every time. This is a slice-wise condition on a product region;
joint space-time integrability and equation-specific conditions are separate. -/
def HasWeakSpatialDerivativeOn {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω : Set (Space d)) (I : Set ℝ) (u : SpaceTime d → F)
    (Dxu : SpaceTime d → (Space d →L[ℝ] F)) : Prop :=
  ∀ᵐ t ∂volume.restrict I,
    HasWeakDerivativeOn Ω (SpaceTime.spaceSlice u t) (SpaceTime.spaceSlice Dxu t)

end AnalysisDefs.Analysis
