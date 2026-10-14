import AnalysisDefs.Analysis.SpaceTime

/-! Interior Banach-valued conservation laws on arbitrary open space-time domains.
The flux is a spatial continuous linear map into the state space. Compact tests
assert no boundary or initial trace. The equation identity and the standard
local-integrability class are separate layers; regularity makes compact-test
terms integrable without repeating that consequence in the equation. -/
noncomputable section
set_option autoImplicit false
namespace AnalysisDefs.Analysis
open MeasureTheory
open scoped AnalysisDefs.SpaceTime

/-- `∂ₜu + divₓ J = g` in the interior, after integration by parts.
The source has a plus sign in this test identity. -/
def SolvesConservationLawOn {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (Q : SpaceTimeDomain d) (u : SpaceTime d → F)
    (J : SpaceTime d → (Space d →L[ℝ] F)) (g : SpaceTime d → F) : Prop :=
  ∀ φ ∈ TestFunctions (Q : Set (SpaceTime d)) ℝ,
    (∫ z in (Q : Set (SpaceTime d)),
      (∂ₜ φ z) • u z + J z (∇ₓ φ z) + φ z • g z) = 0

/-- Standard local regularity for a Banach-valued interior conservation law.
This class contains analytic hypotheses, independently of the equation. -/
structure ConservationRegularityOn {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (Q : SpaceTimeDomain d) (u : SpaceTime d → F)
    (J : SpaceTime d → (Space d →L[ℝ] F)) (g : SpaceTime d → F) : Prop where
  state : LocallyIntegrableOn u Q volume
  flux : LocallyIntegrableOn J Q volume
  source : LocallyIntegrableOn g Q volume

end AnalysisDefs.Analysis
