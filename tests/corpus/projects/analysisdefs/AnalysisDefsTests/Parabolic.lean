import AnalysisDefs.Analysis.SpaceTime
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! Research-facing weak parabolic clients. Coefficients may be bounded,
measurable, nonsymmetric and discontinuous. The spatial gradient is supplied
and verified weakly; no classical derivative of the coefficient or time
derivative of the solution is assumed. No existence statement is asserted. -/
noncomputable section
set_option autoImplicit false
namespace AnalysisDefsTests.Parabolic
open AnalysisDefs AnalysisDefs.Analysis MeasureTheory TopologicalSpace
open scoped AnalysisDefs.SpaceTime InnerProductSpace ENNReal

-- Product regions use ordinary product membership and volume.
example {d : ℕ} (Ω : Set (Space d)) (I : Set ℝ) (z : SpaceTime d) :
    z ∈ (Ω ×ˢ I : Set (SpaceTime d)) ↔ z.x ∈ Ω ∧ z.t ∈ I := Iff.rfl

example {d : ℕ} (Ω : Set (Space d)) (I : Set ℝ) (φ : SpaceTime d → ℝ) :
    (φ ∈ TestFunctions (Ω ×ˢ I) ℝ) =
      (φ ∈ TestFunctions (SpaceTime.cylinder Ω I) ℝ) := rfl

example {d : ℕ} (Ω : Set (Space d)) (I : Set ℝ) (f : SpaceTime d → ℝ) :
    (∫ z in Ω ×ˢ I, f z) =
      ∫ z in SpaceTime.cylinder Ω I, f z := rfl

/-- `∂ₜu - divₓ(A G) = f + divₓF`, with `G = ∇ₓu` weakly.
Compact interior tests impose no initial or boundary condition. -/
def weakDivergenceEquation {d : ℕ} (Ω : SpatialDomain d) (I : Opens ℝ)
    (A : SpaceTime d → (Space d →L[ℝ] Space d)) (u : SpaceTime d → ℝ)
    (G : SpaceTime d → Space d) (f : SpaceTime d → ℝ) (F : SpaceTime d → Space d) : Prop :=
  let Q := SpaceTime.cylinder Ω I
  ∀ φ ∈ TestFunctions Q ℝ,
    (∫ z in Q, -u z * ∂ₜ φ z + ⟪A z (G z), ∇ₓ φ z⟫_ℝ) =
      ∫ z in Q, f z * φ z - ⟪F z, ∇ₓ φ z⟫_ℝ

/-- Bounded measurable, possibly nonsymmetric uniformly elliptic coefficients. -/
structure ParabolicCoefficients {d : ℕ} (Ω : SpatialDomain d) (I : Opens ℝ)
    (A : SpaceTime d → (Space d →L[ℝ] Space d)) (lam Λ : ℝ) : Prop where
  positive : 0 < lam
  boundsOrdered : lam ≤ Λ
  measurable : AEStronglyMeasurable A (volume.restrict (SpaceTime.cylinder Ω I))
  bounded : ∀ᵐ z ∂volume.restrict (SpaceTime.cylinder Ω I), ‖A z‖ ≤ Λ
  elliptic : ∀ᵐ z ∂volume.restrict (SpaceTime.cylinder Ω I),
    ∀ ξ : Space d, lam * ‖ξ‖ ^ 2 ≤ ⟪A z ξ, ξ⟫_ℝ

/-- L² state, supplied gradient and data on the product domain. -/
structure ParabolicEnergy {d : ℕ} (Ω : SpatialDomain d) (I : Opens ℝ)
    (u : SpaceTime d → ℝ) (G : SpaceTime d → Space d)
    (f : SpaceTime d → ℝ) (F : SpaceTime d → Space d) : Prop where
  state : MemLp u 2 (volume.restrict (SpaceTime.cylinder Ω I))
  gradient : MemLp G 2 (volume.restrict (SpaceTime.cylinder Ω I))
  scalarSource : MemLp f 2 (volume.restrict (SpaceTime.cylinder Ω I))
  divergenceSource : MemLp F 2 (volume.restrict (SpaceTime.cylinder Ω I))

/-- A standard L² weak parabolic class, composed from coefficient hypotheses,
energy regularity, the supplied weak gradient relation and the equation. -/
structure roughParabolicProblem {d : ℕ} (Ω : SpatialDomain d) (I : Opens ℝ)
    (A : SpaceTime d → (Space d →L[ℝ] Space d)) (lam Λ : ℝ)
    (u : SpaceTime d → ℝ) (G : SpaceTime d → Space d)
    (f : SpaceTime d → ℝ) (F : SpaceTime d → Space d) : Prop where
  coefficients : ParabolicCoefficients Ω I A lam Λ
  energy : ParabolicEnergy Ω I u G f F
  weakGradient : HasWeakSpatialDerivativeOn Ω I u (fun z => innerSL ℝ (G z))
  equation : weakDivergenceEquation Ω I A u G f F

/-- A concrete jump across a spatial interface; its derivative is not required. -/
def layeredCoefficient (z : SpaceTime 3) : ℝ³ →L[ℝ] ℝ³ :=
  if z.x 0 < 0 then ContinuousLinearMap.id ℝ ℝ³
  else 2 • ContinuousLinearMap.id ℝ ℝ³

/-- The same weak equation with the discontinuous coefficient above. -/
def layeredProblem (Ω : SpatialDomain 3) (I : Opens ℝ)
    (u f : SpaceTime 3 → ℝ) (G F : SpaceTime 3 → ℝ³) : Prop :=
  roughParabolicProblem Ω I layeredCoefficient 1 2 u G f F

end AnalysisDefsTests.Parabolic
