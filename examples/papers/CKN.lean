-- Copyright (c) 2026 Scott Armstrong and Vlad Vicol.
-- Released under Apache 2.0 license.


import LeanPrint.Presentation
import LeanPrint.Export
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Topology.MetricSpace.Snowflaking

/-!
# The Caffarelli–Kohn–Nirenberg theorems

A standalone, Mathlib-only statement of Theorems A, B and C. Space-time has
ordinary coordinates for the Navier–Stokes equations and the parabolic metric
only where that metric is mathematically relevant.
-/



open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

set_option autoImplicit false
set_option LeanPrint.showScalarTypes false

noncomputable section

namespace CKNChallenge

/-! ## Local weak Navier–Stokes solutions -/

tex_section "Local weak Navier–Stokes solutions"

/-- Three-dimensional Euclidean space. -/
@[renders_transparently]
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The usual notation for a Hilbert-valued `L²` space. -/
@[renders_transparently]
local notation "L²(" α ", " E ")" => Lp E 2 (volume : Measure α)

/-! ### Test functions and spatial differential operators -/

open scoped ContDiff in
/-- Smooth compactly supported `Y`-valued functions supported in `Ω`. -/
@[tex "Test functions", tex_notation "C^\\infty_c(@Ω@;@Y@)"]
def testFunctions
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Ω : Set X) : Set (X → Y) :=
  {φ | ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω}

/-- Spatial Fréchet derivative, with time held fixed. -/
@[renders_transparently]
local notation "Dₓ" g:arg z:arg =>
  fderiv ℝ (fun x : ℝ³ ↦ g (x, Prod.snd z)) (Prod.fst z)

/-- Time derivative, with the spatial coordinate held fixed. -/
@[renders_transparently]
local notation "∂ₜ" g:arg z:arg =>
  fderiv ℝ (fun t : ℝ ↦ g (Prod.fst z, t)) (Prod.snd z) 1

/-- Spatial gradient of a scalar-valued function. -/
@[renders_transparently]
local notation "∇ₓ" g:arg z:arg =>
  gradient (fun x : ℝ³ ↦ g (x, Prod.snd z)) (Prod.fst z)

/-- Spatial divergence, the trace of the spatial derivative. -/
@[renders_transparently]
local notation "divₓ" g:arg z:arg =>
  LinearMap.trace ℝ ℝ³ (ContinuousLinearMap.toLinearMap (Dₓ g z))

/-- Spatial Laplacian, with time held fixed. -/
@[renders_transparently]
local notation "Δₓ" g:arg z:arg =>
  Laplacian.laplacian (F := ℝ³ → _) (fun x : ℝ³ ↦ g (x, Prod.snd z)) (Prod.fst z)

/-- Hilbert–Schmidt inner product of linear maps. -/
@[renders_transparently]
local notation "⟪" A ", " B "⟫ₕₛ" =>
  LinearMap.trace ℝ ℝ³
    (ContinuousLinearMap.toLinearMap (ContinuousLinearMap.adjoint A ∘L B))

/-- Rank-one operator: `u ⊗ᵣ v` sends `w` to `⟪v, w⟫_ℝ • u`. -/
@[renders_transparently]
local infixr:100 " ⊗ᵣ " => InnerProductSpace.rankOne ℝ

/-- `Du` is the weak derivative of `u` on `U` for the ambient measure. The
definition is coordinate-free for real Hilbert spaces equipped with a measure.
-/
@[tex "Weak derivatives", tex_notation "D(@u@)=@Du@\\ \\text{weakly on }@U@" (prec := 50)]
structure HasWeakDerivativeOn
    {X Y : Type*}
    [MeasureSpace X]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : Set X) (u : X → Y) (Du : X → (X →L[ℝ] Y)) : Prop where
  /-- Local integrability of the function. -/
  functionLocallyIntegrable : LocallyIntegrableOn u U volume
  /-- Local integrability of its derivative. -/
  derivativeLocallyIntegrable : LocallyIntegrableOn Du U volume
  /-- Integration by parts against compactly supported tests. -/
  integral_eq : ∀ φ ∈ testFunctions ℝ U, ∀ v (y' : Y →L[ℝ] ℝ),
    ∫ x in U, φ x * y' (Du x v) ∂volume =
      -∫ x in U, ⟪∇ φ x, v⟫_ℝ * y' (u x) ∂volume

/-! ### The solution class -/

/-- The fields of the Navier–Stokes system together with a chosen global weak
spatial gradient of the velocity. -/
@[tex_name "\\mathsf{Data}"]
structure NSEData (Ω : Set ℝ³) (I : Set ℝ) where
  /-- The spatial domain is open. -/
  isOpenSpace : IsOpen Ω
  /-- The time domain is open. -/
  isOpenTime : IsOpen I
  /-- The time domain is an interval. -/
  ordConnectedTime : OrdConnected I
  /-- Velocity. -/
  u : ℝ³ × ℝ → ℝ³
  /-- Chosen weak spatial gradient. -/
  Dxu : ℝ³ × ℝ → (ℝ³ →L[ℝ] ℝ³)
  /-- Pressure. -/
  p : ℝ³ × ℝ → ℝ
  /-- External force. -/
  f : ℝ³ × ℝ → ℝ³
  /-- The chosen gradient agrees with the weak derivative at almost every time. -/
  weakDerivative :
    ∀ᵐ t ∂volume.restrict I,
      HasWeakDerivativeOn Ω (fun x ↦ u (x, t)) (fun x ↦ Dxu (x, t))

attribute [tex_name "D_xu"] NSEData.Dxu
attribute [tex "Navier–Stokes data"] NSEData

/-- `U ⋐ Ω` means that the closure of `U` is compact and contained in `Ω`. -/
@[tex "Compact containment", tex_notation "@U@\\Subset @Ω@" (prec := 50)]
def IsCompactlyContained
    {X : Type*} [TopologicalSpace X] (U Ω : Set X) : Prop :=
  IsCompact (closure U) ∧ closure U ⊆ Ω

/-- Compact containment: the closure of the first set is compact and lies in the second. -/
@[renders_transparently]
local infix:50 " ⋐ " => IsCompactlyContained

/-- The energy-class bounds on a fixed space-time product set `U × J`. -/
@[tex "Energy regularity", tex_notation "\\mathsf{Energy}_{@q@}(@data@;@U@\\times @J@)"]
structure HasEnergyRegularityOn
    {Ω : Set ℝ³} {I : Set ℝ} (data : NSEData Ω I) (q : ℝ≥0)
    (U : Set ℝ³) (J : Set ℝ) : Prop where
  /-- Uniform-in-time local kinetic energy. -/
  velocityTimeBound :
    essSup (fun t ↦ eLpNorm (fun x ↦ data.u (x, t)) 2
      (volume.restrict U)) (volume.restrict J) < ∞
  /-- Local square integrability of the velocity. -/
  velocityMemLp : MemLp data.u 2 (volume.restrict (U ×ˢ J))
  /-- Local square integrability of the gradient. -/
  gradientMemLp : MemLp data.Dxu 2 (volume.restrict (U ×ˢ J))
  /-- Local integrability of the pressure. -/
  pressureMemLp : MemLp data.p (3 / 2) (volume.restrict (U ×ˢ J))
  /-- Local integrability of the force. -/
  forceMemLp : MemLp data.f q (volume.restrict (U ×ˢ J))

/-- The incompressibility and momentum equations in distributional form. -/
@[tex "Distributional equations", tex_name "\\mathsf{NSE}_{\\mathrm{dist}}"]
structure SolvesDistributionalNSE
    {Ω : Set ℝ³} {I : Set ℝ} (data : NSEData Ω I) : Prop where
  /-- Incompressibility. -/
  incompressible : ∀ ψ ∈ testFunctions ℝ (Ω ×ˢ I),
    ∫ z in Ω ×ˢ I, ⟪data.u z, ∇ₓ ψ z⟫_ℝ = 0
  /-- Momentum balance. -/
  momentum : ∀ φ ∈ testFunctions ℝ³ (Ω ×ˢ I),
    ∫ z in Ω ×ˢ I,
      ⟪data.u z, ∂ₜ φ z⟫_ℝ
        + ⟪data.u z ⊗ᵣ data.u z, Dₓ φ z⟫ₕₛ
        - ⟪data.Dxu z, Dₓ φ z⟫ₕₛ
        + data.p z * divₓ φ z
        + ⟪data.f z, φ z⟫_ℝ = 0

/-- The local energy inequality for nonnegative test functions. -/
@[tex "Local energy inequality", tex_name "\\mathsf{LEI}"]
def SatisfiesLocalEnergyInequality
    {Ω : Set ℝ³} {I : Set ℝ} (data : NSEData Ω I) : Prop :=
  ∀ ψ ∈ testFunctions ℝ (Ω ×ˢ I), (∀ z, 0 ≤ ψ z) →
    2 * ∫ z in Ω ×ˢ I, ⟪data.Dxu z, data.Dxu z⟫ₕₛ * ψ z ≤
      ∫ z in Ω ×ˢ I,
        ‖data.u z‖ ^ 2 * (∂ₜ ψ z + Δₓ ψ z)
          + (‖data.u z‖ ^ 2 + 2 * data.p z) * ⟪data.u z, ∇ₓ ψ z⟫_ℝ
          + 2 * ⟪data.f z, data.u z⟫_ℝ * ψ z

/-- A local suitable weak solution: finite-energy data satisfying the
distributional Navier–Stokes equations and the local energy inequality. -/
@[tex "Suitable weak solutions", tex_notation "\\mathsf{Suitable}_{@q@}(@Ω@,@I@)"]
structure LocalWeakNSESolution
    (Ω : Set ℝ³) (I : Set ℝ) (q : ℝ≥0)
    extends NSEData Ω I where
  /-- Energy bounds on compactly contained products. -/
  energyRegularity : ∀ (U : Set ℝ³) (J : Set ℝ),
    IsOpen U ∧ U ⋐ Ω ∧ OrdConnected J ∧ J ⋐ I →
      HasEnergyRegularityOn toNSEData q U J
  /-- Distributional equations. -/
  equations : SolvesDistributionalNSE toNSEData
  /-- Local energy inequality. -/
  energyInequality : SatisfiesLocalEnergyInequality toNSEData

/-! ## Parabolic geometry and regularity -/

tex_section "Parabolic geometry and regularity"

/-- Real time with distance equal to the square root of the ordinary distance.
Together with Euclidean space, this gives the parabolic space-time metric. -/
@[tex_name "\\mathbb R_{\\mathrm{par}}"]
abbrev Rpar :=
  Metric.Snowflaking ℝ (1 / 2 : ℝ) (by norm_num) (by norm_num)

-- Curate the annotated mathematics; the two Borel instances below are Lean setup.
#render Rpar as "Parabolic time"

instance : MeasurableSpace Rpar := borel Rpar
instance : BorelSpace Rpar := ⟨rfl⟩

/-- The coordinate identification keeps the spatial and time coordinates.
It is a homeomorphism, not an isometry: the source uses the square-root
distance in time, while the target uses ordinary real time. -/
@[tex_name "\\iota"]
def parabolicCoordinates : (ℝ³ × Rpar) ≃ₜ (ℝ³ × ℝ) :=
  (Homeomorph.refl ℝ³).prodCongr Metric.Snowflaking.homeomorph

/-- Hausdorff measure for the parabolic metric, written in ordinary
space-time coordinates through the coordinate identification. The metric on
the source is the maximum of the Euclidean spatial distance and the
square-root time distance. -/
@[tex_notation "\\mathcal H^{@d@}_{\\mathrm{par}}"]
def parabolicHausdorffMeasure (d : ℝ) : Measure (ℝ³ × ℝ) :=
  Measure.map parabolicCoordinates.toMeasurableEquiv
    (Measure.hausdorffMeasure (X := ℝ³ × Rpar) d)

#render_group [parabolicCoordinates, parabolicHausdorffMeasure] as "Parabolic Hausdorff measure"

/-- Backward cylinders, with top centre `z₀` defaulting to the origin. -/
@[tex "Backward cylinders", tex_notation "Q_{@r@}(@z₀@)"]
abbrev Q (r : ℝ) (z₀ : ℝ³ × ℝ := 0) : Set (ℝ³ × ℝ) :=
  Metric.ball z₀.1 r ×ˢ Ioc (z₀.2 - r ^ 2) z₀.2

/-- The Hölder norm of an almost-everywhere equivalence class: the infimum,
over all representatives, of the supremum norm plus Hölder seminorm. -/
@[tex "Almost-everywhere Hölder norm", tex_notation "\\|@g@\\|_{C^{@γ@}_{\\mathrm{ae}}(@U@)}"]
def aeHolderNormOn
    {X Y : Type*} [PseudoEMetricSpace X] [MeasureSpace X]
    [SeminormedAddCommGroup Y]
    (U : Set X) (g : X → Y) (γ : ℝ≥0) : ℝ≥0∞ :=
  ⨅ (w : X → Y) (_ : w =ᵐ[volume.restrict U] g),
    (⨆ x : U, ‖w x‖ₑ) + eHolderNorm γ (U.domRestrict w)

/-- Local Hölder regularity at a point, for arbitrary metric-measure spaces. -/
@[tex "Regular points", tex_notation "\\mathsf{Regular}(@u@;@x₀@)"]
def IsHolderRegularPoint
    {X Y : Type*} [PseudoEMetricSpace X] [MeasureSpace X]
    [SeminormedAddCommGroup Y]
    (u : X → Y) (x₀ : X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧
    ∃ γ : ℝ≥0, 0 < γ ∧ γ ≤ 1 ∧ aeHolderNormOn U u γ < ∞

/-- The points of `Ω` where `u` has no local Hölder representative. Ordinary
space-time Hölder regularity is used here; on bounded cylinders it is
equivalent to parabolic Hölder regularity after halving the exponent. -/
@[tex "The singular set", tex_notation "\\Sigma(@u@;@Ω@\\times @I@)"]
def singularSet
    (Ω : Set ℝ³) (I : Set ℝ) (u : ℝ³ × ℝ → ℝ³) : Set (ℝ³ × ℝ) :=
  {z ∈ Ω ×ˢ I | ¬IsHolderRegularPoint u z}

/-! ## The three theorems -/

tex_section "The three theorems"

/-- Theorem A: scale-invariant smallness on the unit cylinder gives a
quantitatively Hölder representative on the half-cylinder. -/
@[tex "Theorem A · Smallness of the velocity, pressure and force"]
theorem epsilonRegularityL3 (q : ℝ≥0) (hq : 5 / 2 < q) :
    ∃ ε₀ γ₀ C₄ : ℝ≥0,
      0 < ε₀ ∧ 0 < γ₀ ∧ γ₀ ≤ 2 / 3 ∧
      ∀ (Ω : Set ℝ³) (I : Set ℝ) (sol : LocalWeakNSESolution Ω I q),
        let ⟨_, _, _, u, Dₓu, p, f, _⟩ := sol.toNSEData
        closure (Q 1) ⊆ Ω ×ˢ I →
        (∫⁻ z in Q 1,
          ‖u z‖ₑ ^ (3 : ℝ) + ‖p z‖ₑ ^ (3 / 2 : ℝ) +
            ‖f z‖ₑ ^ (q : ℝ)) ≤ ε₀ →
        aeHolderNormOn (closure (Q (1 / 2))) u γ₀ ≤ C₄ := by sorry

/-- The squared scale-invariant Dirichlet energy from Theorem B. -/
@[tex "Scaled gradient energy", tex_notation "\\beta_{@Dₓu@}^{2}(@z₀@,@r@)"]
def betaSq
    (Dₓu : ℝ³ × ℝ → (ℝ³ →L[ℝ] ℝ³)) (z₀ : ℝ³ × ℝ) (r : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal r)⁻¹ *
    ∫⁻ z in Q r z₀, ENNReal.ofReal ⟪Dₓu z, Dₓu z⟫ₕₛ

/-- Squared scale-invariant gradient energy, as defined above. -/
@[renders_transparently]
local notation "β²" => betaSq

/-- Theorem B: sufficiently small limiting scaled gradient energy makes an
interior point regular. -/
@[tex "Theorem B · Smallness of the scaled gradient energy"]
theorem epsilonRegularityGradient (q : ℝ≥0) (hq : 5 / 2 < q) :
    ∃ ε₁ : ℝ≥0, 0 < ε₁ ∧
      ∀ (Ω : Set ℝ³) (I : Set ℝ) (sol : LocalWeakNSESolution Ω I q),
        let ⟨_, _, _, u, Dₓu, p, f, _⟩ := sol.toNSEData
        ∀ z₀ ∈ Ω ×ˢ I,
        limsup (β² Dₓu z₀) (𝓝[>] (0 : ℝ)) < ε₁ ^ 2 →
        z₀ ∉ singularSet Ω I u := by sorry

/-- Theorem C: the singular set has zero one-dimensional parabolic Hausdorff
measure. -/
@[tex "Theorem C · Partial regularity"]
theorem caffarelliKohnNirenberg (q : ℝ≥0) (hq : 5 / 2 < q) :
    ∀ (Ω : Set ℝ³) (I : Set ℝ) (sol : LocalWeakNSESolution Ω I q),
      let ⟨_, _, _, u, Dₓu, p, f, _⟩ := sol.toNSEData
      parabolicHausdorffMeasure 1 (singularSet Ω I u) = 0 := by sorry

end CKNChallenge
