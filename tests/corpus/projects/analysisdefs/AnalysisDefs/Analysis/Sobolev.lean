import AnalysisDefs.Analysis.WeakDerivative
import AnalysisDefs.Analysis.Local
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! First-order Sobolev spaces as sets of ambient representatives. These are
not a.e. quotient spaces and carry no new normed or complete-space instances.
The standard Sobolev membership predicates require an open domain explicitly;
they do not interpret vacuous ambient test identities on thin sets as regularity.
Weak differentiation is on finite-dimensional real inner-product spaces with
additive Haar measure; arbitrary weighted measures are not part of this API.
Differential Lp bounds and approximation use the continuous linear map's operator
norm, not a coordinate jet or Hilbert–Schmidt norm. -/
noncomputable section
namespace AnalysisDefs.Analysis
open MeasureTheory TopologicalSpace
open scoped ENNReal

variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The extended H¹ norm of `f` on an open region, with the whole space as default.
The infimum ranges over its weak differentials, which agree almost everywhere
on the region. It is `∞` when no weak differential has finite L² energy; no
derivative representative or membership certificate is an argument of the norm.

As in `W1p`, the differential uses the operator norm. For scalar-valued functions
this is the usual gradient norm; for general targets it is the Banach Sobolev
norm convention, not a Hilbert–Schmidt norm. Non-open regions have no admissible
weak differential under `HasWeakDerivativeOn` and hence give `∞`. -/
def h1Norm (f : E → F) (Ω : Set E := Set.univ) (μ : Measure E := volume)
    [Measure.IsAddHaarMeasure μ] : ℝ≥0∞ :=
  ⨅ Df : E → (E →L[ℝ] F), ⨅ (_ : HasWeakDerivativeOn Ω f Df μ),
    ((eLpNorm f 2 (μ.restrict Ω)) ^ 2 +
      (eLpNorm Df 2 (μ.restrict Ω)) ^ 2) ^ (1 / 2 : ℝ)

/-- W¹,ᵖ(Ω;F) on an open domain, for 1 ≤ p ≤ ∞: Lp function and an Lp supplied weak differential.
Local integrability is included by the weak differential relation. -/
def W1p (Ω : Set E) (p : ℝ≥0∞) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure E := volume) [Measure.IsAddHaarMeasure μ] : Set (E → F) :=
  {u | IsOpen Ω ∧ 1 ≤ p ∧ MemLp u p (μ.restrict Ω) ∧
    ∃ Du : E → (E →L[ℝ] F),
      MemLp Du p (μ.restrict Ω) ∧ HasWeakDerivativeOn Ω u Du μ}

/-- H¹ membership is exactly the p=2 specialization of W¹,ᵖ, with the same
operator-norm differential convention; this does not construct a Hilbert space. -/
abbrev H1 (Ω : Set E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E := volume) [Measure.IsAddHaarMeasure μ] : Set (E → F) :=
  W1p Ω 2 F μ

/-- Local W¹,ᵖ membership, using the common relatively-compact-open localization. -/
def W1pLocal (Ω : Set E) (p : ℝ≥0∞) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure E := volume) [Measure.IsAddHaarMeasure μ] : Set (E → F) :=
  {u | IsOpen Ω ∧ u ∈ localize Ω (fun U => W1p U p F μ)}

/-- A compact smooth sequence converging in function and differential Lp norms.
The differential uses the same operator norm as W¹,ᵖ membership. -/
structure IsSobolevApproximation (Ω : Set E) (p : ℝ≥0∞) (u : E → F)
    (Du : E → (E →L[ℝ] F)) (φ : ℕ → E → F)
    (μ : Measure E := volume) [Measure.IsAddHaarMeasure μ] : Prop where
  testFunctions : ∀ n, φ n ∈ TestFunctions Ω F
  functionConvergence : Filter.Tendsto
    (fun n => eLpNorm (φ n - u) p (μ.restrict Ω))
    Filter.atTop (nhds 0)
  derivativeConvergence : Filter.Tendsto
    (fun n => eLpNorm (fderiv ℝ (φ n) - Du) p (μ.restrict Ω))
    Filter.atTop (nhds 0)

/-- W¹,ᵖ₀ membership through compact-smooth approximation in function Lp norm and
whole-differential Lp operator norm. This defines the compact-core closure, including
p=∞ if requested; no zero-trace equivalence is asserted. -/
def W1pZero (Ω : Set E) (p : ℝ≥0∞) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure E := volume) [Measure.IsAddHaarMeasure μ] : Set (E → F) :=
  {u | IsOpen Ω ∧ 1 ≤ p ∧ MemLp u p (μ.restrict Ω) ∧
    ∃ Du : E → (E →L[ℝ] F),
      MemLp Du p (μ.restrict Ω) ∧ HasWeakDerivativeOn Ω u Du μ ∧
      ∃ φ : ℕ → E → F, IsSobolevApproximation Ω p u Du φ μ}


end AnalysisDefs.Analysis
