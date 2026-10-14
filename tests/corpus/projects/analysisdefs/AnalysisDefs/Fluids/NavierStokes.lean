/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol.
Released under Apache 2.0 license.
Adapted from the standalone CKN comparator; definitions only.
Ordinary product coordinates are relabelled as the distinct SpaceTime carrier.
No analytic equivalence with the source is asserted here.
-/

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import AnalysisDefs.Geometry.Euclidean
import AnalysisDefs.Analysis.WeakDerivative
import AnalysisDefs.Analysis.TestFunctions
import AnalysisDefs.Analysis.Differential
import AnalysisDefs.Analysis.SpaceTime
import AnalysisDefs.Geometry.Domain


open MeasureTheory Set
open AnalysisDefs AnalysisDefs.Analysis AnalysisDefs.Geometry
open scoped ENNReal InnerProductSpace NNReal Topology AnalysisDefs.SpaceTime AnalysisDefs.Analysis

set_option autoImplicit false

noncomputable section

namespace AnalysisDefs.Fluids.NavierStokes

/-- The Navier–Stokes fields on an open space-time cylinder, with a chosen
weak spatial differential of the velocity, as in the original comparator.
Energy bounds and equations are separate layers. -/
structure NSEData {d : ℕ} (Ω : Set (Space d)) (I : Set ℝ) where
  isOpenSpace : IsOpen Ω
  isOpenTime : IsOpen I
  ordConnectedTime : OrdConnected I
  u : SpaceTime d → Space d
  Dxu : SpaceTime d → (Space d →L[ℝ] Space d)
  p : SpaceTime d → ℝ
  f : SpaceTime d → Space d
  weakDerivative : HasWeakSpatialDerivativeOn Ω I u Dxu

/-- The incompressibility and momentum identities,
without any considerations on data regularity, domain regularity and topology. -/
structure SolvesDistributionalNSE {d : ℕ} (ν : ℝ)
    (Ω : Set (Space d)) (I : Set ℝ) (data : NSEData Ω I) : Prop where
  incompressible : ∀ ψ ∈ TestFunctions (Ω ×ˢ I) ℝ,
    ∫ z in Ω ×ˢ I, ⟪data.u z, ∇ₓ ψ z⟫_ℝ = 0
  momentum : ∀ φ ∈ TestFunctions (Ω ×ˢ I) (Space d),
    ∫ z in Ω ×ˢ I,
      ⟪data.u z, ∂ₜ φ z⟫_ℝ
        + ⟪data.u z ⊗ᵣ data.u z, Dₓ φ z⟫ₕₛ
        - ν * ⟪data.Dxu z, Dₓ φ z⟫ₕₛ
        + data.p z * divₓ φ z
        + ⟪data.f z, φ z⟫_ℝ = 0

/-- The local energy inequality, as in the original comparator.
Regularity is a separate layer of the chosen solution class. -/
def SatisfiesLocalEnergyInequality {d : ℕ} (ν : ℝ)
    (Ω : Set (Space d)) (I : Set ℝ) (data : NSEData Ω I) : Prop :=
  ∀ ψ ∈ TestFunctions (Ω ×ˢ I) ℝ,
    (∀ z, 0 ≤ ψ z) →
    2 * ν * ∫ z in Ω ×ˢ I, ⟪data.Dxu z, data.Dxu z⟫ₕₛ * ψ z ≤
      ∫ z in Ω ×ˢ I,
        ‖data.u z‖ ^ 2 * (∂ₜ ψ z + ν * Δₓ ψ z)
          + (‖data.u z‖ ^ 2 + 2 * data.p z) * ⟪data.u z, ∇ₓ ψ z⟫_ℝ
          + 2 * ⟪data.f z, data.u z⟫_ℝ * ψ z

end AnalysisDefs.Fluids.NavierStokes
