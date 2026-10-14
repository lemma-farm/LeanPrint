/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol.
Released under Apache 2.0 license.
Definitions of the CKN target propositions; no proof or assertion of truth.
Source: scottnarmstrong/CaffarelliKohnNirenberg, commit
c26903f8e38b7b5a4594c80892e51b0599e8fd82, comparators/Challenge.lean.
-/

import LeanPrint.Export
import AnalysisDefs.Fluids.Defs
import AnalysisDefs.Geometry.Parabolic
import AnalysisDefs.Analysis.Holder
import AnalysisDefs.Analysis.Local


open Filter MeasureTheory Set
open AnalysisDefs AnalysisDefs.Analysis AnalysisDefs.Geometry AnalysisDefs.Fluids.NavierStokes
open scoped ENNReal InnerProductSpace NNReal Topology AnalysisDefs.Analysis AnalysisDefs.Geometry

set_option autoImplicit false

noncomputable section

namespace Targets.CKN

-- Display the existing shared declarations; no additional Lean vocabulary.
attribute [local tex_name r"\mathsf{Data}"] NSEData
attribute [local tex_name r"D_xu"] NSEData.Dxu
attribute [local tex_notation r"@data@\text{ solves NSE distributionally}\allowbreak\text{ on }@Ω@\times @I@\allowbreak\text{ at viscosity }@ν@"]
  SolvesDistributionalNSE
attribute [local tex_notation r"@data@\text{ satisfies the local energy inequality}\allowbreak\text{ on }@Ω@\times @I@\allowbreak\text{ at viscosity }@ν@"]
  SatisfiesLocalEnergyInequality

@[tex "Suitable weak solutions"] section SuitableSolutions

/-- Energy bounds for velocity u, its chosen weak spatial gradient Dₓu,
pressure p and force f. Gradient membership uses the operator norm;
dissipation and scaled energy use the Hilbert–Schmidt pairing. -/
@[tex "Local energy regularity", tex_notation r"@data@\text{ satisfies the energy bounds}\allowbreak\text{ on }@U@\times @J@\allowbreak\text{ with force exponent }@q@"]
structure HasEnergyRegularityOn {d : ℕ} {Ω : Set (Space d)} {I : Set ℝ} (q : ℝ≥0)
    (U : Set (Space d)) (J : Set ℝ) (data : NSEData Ω I) : Prop
  unpack data as ⟨_, _, _, u, Dₓu, p, f, _⟩
where
  /-- Uniform-in-time local kinetic energy. -/
  velocityTimeBound : essSup
    (fun t ↦ eLpNorm (fun x ↦ u ⟨x, t⟩) 2 (volume.restrict U))
    (volume.restrict J) < ∞
  /-- Square-integrable velocity. -/
  velocityMemLp : MemLp u 2 (volume.restrict (U ×ˢ J))
  /-- Square-integrable weak spatial gradient. -/
  gradientMemLp : MemLp Dₓu 2 (volume.restrict (U ×ˢ J))
  /-- Pressure integrability. -/
  pressureMemLp : MemLp p (3 / 2) (volume.restrict (U ×ˢ J))
  /-- Force integrability. -/
  forceMemLp : MemLp f q (volume.restrict (U ×ˢ J))

/-- The energy bounds hold on every compactly contained product. The data
also satisfy the distributional Navier–Stokes equations (NSE) and the local
energy inequality (LEI), both with viscosity ν. -/
@[tex "The suitable solution conditions", tex_notation r"@data@\text{ is a suitable weak solution}\allowbreak\text{ on }@Ω@\times @I@\allowbreak\text{ with viscosity }@ν@\allowbreak\text{ and force exponent }@q@"]
structure IsSuitableWeakSolution {d : ℕ} (ν : ℝ) (q : ℝ≥0)
    (Ω : Set (Space d)) (I : Set ℝ) (data : NSEData Ω I) : Prop where
  energyRegularity : ∀ (U : Set (Space d)) (J : Set ℝ),
    IsOpen U → U ⋐ Ω →
    OrdConnected J → J ⋐ I →
    HasEnergyRegularityOn q U J data
  equations : SolvesDistributionalNSE ν Ω I data
  localEnergy : SatisfiesLocalEnergyInequality ν Ω I data

/-- Navier–Stokes data satisfying the preceding suitable-solution conditions. -/
@[tex "Suitable weak solutions", tex_notation r"\mathcal S_{@ν@,@q@}(@Ω@,@I@)"]
structure SuitableWeakSolution {d : ℕ} (ν : ℝ) (q : ℝ≥0)
    (Ω : Set (Space d)) (I : Set ℝ) extends NSEData Ω I where
  /-- The underlying data satisfy all the preceding conditions. -/
  suitable : IsSuitableWeakSolution ν q Ω I toNSEData

attribute [tex_name "data"] SuitableWeakSolution.toNSEData

/-- A suitable solution can be used directly wherever its underlying NSE data are expected. -/
instance {d : ℕ} {ν : ℝ} {q : ℝ≥0} {Ω : Set (Space d)} {I : Set ℝ} :
    CoeOut (SuitableWeakSolution ν q Ω I) (NSEData Ω I) :=
  ⟨SuitableWeakSolution.toNSEData⟩

end SuitableSolutions

@[tex "Parabolic regularity"] section ParabolicRegularity

/-- Backward cylinder with radius r and top centre z₀; the top time is included. -/
@[tex "Backward cylinders", tex_notation r"Q_{@r@}(@z₀@)"]
private abbrev Q (r : ℝ) (z₀ : SpaceTime 3 := SpaceTime.origin 3) : Set (SpaceTime 3) :=
  Parabolic.backwardCylinderIoc r z₀

/-- The CKN singular set: interior points with no local Hölder representative.
Ordinary spacetime regularity is used, as in the source comparator. -/
@[tex "The singular set", tex_notation r"\Sigma(@u@;@Ω@\times @I@)"]
def singularSet (Ω : Set ℝ³) (I : Set ℝ) (u : SpaceTime 3 → ℝ³) : Set (SpaceTime 3) :=
  {z ∈ Ω ×ˢ I |
    ¬(Near[z] (fun v U => ∃ γ : ℝ≥0, 0 < γ ∧ γ ≤ 1 ∧ aeHolderNormOn U v γ volume < ∞)) u}

end ParabolicRegularity

@[tex "The three target propositions"] section TargetPropositions

/-- Theorem A as a proposition: normalized unit-cylinder smallness gives
quantitative Hölder regularity on the closed half-cylinder. Viscosity is one. -/
@[tex "Theorem A · Smallness of velocity, pressure and force", tex_notation r"\mathsf{A}(@q@)"]
def epsilonRegularityL3 (q : ℝ≥0) (_hq : 5 / 2 < q) : Prop :=
  ∃ ε₀ γ₀ C₄ : ℝ≥0,
    0 < ε₀ ∧ 0 < γ₀ ∧ γ₀ ≤ 2 / 3 ∧
    ∀ (Ω : Set ℝ³) (I : Set ℝ) (sol : SuitableWeakSolution 1 q Ω I),
      unpack sol as ⟨⟨_, _, _, u, _, p, f, _⟩, _⟩ in
      closure (Q 1) ⊆ Ω ×ˢ I →
      (∫⁻ z in Q 1,
        ‖u z‖ₑ ^ (3 : ℝ) + ‖p z‖ₑ ^ (3 / 2 : ℝ) +
          ‖f z‖ₑ ^ (q : ℝ)) ≤ ε₀ →
      aeHolderNormOn (closure (Q (1 / 2))) u γ₀ volume ≤ C₄

/-- The squared scale-invariant Dirichlet energy:
`β(z₀,r)² = r⁻¹ ∫∫_{Qᵣ(z₀)} |Dₓu|²`. The extended-value conventions are preserved. -/
@[tex "Scaled gradient energy", tex_notation r"\beta_{@Dₓu@}^{2}(@z₀@,@r@)"]
def betaSq (Dₓu : SpaceTime 3 → (ℝ³ →L[ℝ] ℝ³)) (z₀ : SpaceTime 3) (r : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal r)⁻¹ *
    ∫⁻ z in Q r z₀, ENNReal.ofReal ⟪Dₓu z, Dₓu z⟫ₕₛ

@[renders_as r"\ensuremath{\beta^2}"]
local notation "β²" => betaSq

/-- Theorem B as a proposition: strict smallness of the positive-radius
limsup of scaled gradient energy excludes an interior singular point. -/
@[tex "Theorem B · Smallness of the scaled gradient energy", tex_notation r"\mathsf{B}(@q@)"]
def epsilonRegularityGradient (q : ℝ≥0) (_hq : 5 / 2 < q) : Prop :=
  ∃ ε₁ : ℝ≥0, 0 < ε₁ ∧
    ∀ (Ω : Set ℝ³) (I : Set ℝ) (sol : SuitableWeakSolution 1 q Ω I),
      unpack sol as ⟨⟨_, _, _, u, Dₓu, _, _, _⟩, _⟩ in
      ∀ z₀ ∈ Ω ×ˢ I,
      limsup (β² Dₓu z₀) (𝓝[>] (0 : ℝ)) < ε₁ ^ 2 →
      z₀ ∉ singularSet Ω I u

/-- Theorem C as a proposition: zero one-dimensional parabolic Hausdorff
measure of the singular set for every suitable solution with force exponent q. -/
@[tex "Theorem C · Partial regularity", tex_notation r"\mathsf{C}(@q@)"]
def caffarelliKohnNirenberg (q : ℝ≥0) (_hq : 5 / 2 < q) : Prop :=
  ∀ (Ω : Set ℝ³) (I : Set ℝ) (sol : SuitableWeakSolution 1 q Ω I),
    unpack sol as ⟨⟨_, _, _, u, _, _, _, _⟩, _⟩ in
    Parabolic.hausdorffMeasure 3 1 (singularSet Ω I u) = 0

end TargetPropositions

end Targets.CKN
