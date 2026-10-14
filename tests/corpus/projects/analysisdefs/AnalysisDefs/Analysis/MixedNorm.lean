import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! Extended mixed Lp size and membership on explicit product measures.

The inner exponent is spatial and the outer exponent is temporal. The two
measures are parameters; restrictions to domains or time intervals are supplied
as restricted measures. No Banach space, quotient, or Fubini equivalence is
constructed. Exponents inherit Mathlib's eLpNorm convention: zero exponent gives
zero for a.e. strongly measurable inputs, positive finite exponents use the
power integral, and infinity uses essential supremum. Non-a.e.-strongly-
measurable inputs receive infinity. There is no conversion of an infinite inner size to a real zero. The outer
zero-exponent convention still applies; membership separately requires finite
inner sizes almost everywhere.

Membership additionally records joint a.e. strong measurability and a.e. inner
MemLp, rather than inferring them from a finite outer size. This distinction
also matters at the degenerate zero exponents. -/
noncomputable section
set_option autoImplicit false
namespace AnalysisDefs.Analysis
open MeasureTheory
open scoped ENNReal

variable {T X F : Type*} [MeasurableSpace T] [MeasurableSpace X]
  [TopologicalSpace F] [ENorm F]

/-- Extended Lq(time; Lp(space)) size; both measures and exponent order are explicit. -/
def mixedELpNorm (u : T → X → F) (q p : ℝ≥0∞)
    (μ : Measure T) (ν : Measure X) : ℝ≥0∞ :=
  eLpNorm (fun t => eLpNorm (u t) p ν) q μ

/-- Jointly measurable mixed Lp membership with a.e. finite inner Lp slices. -/
structure MemMixedLp (u : T → X → F) (q p : ℝ≥0∞)
    (μ : Measure T) (ν : Measure X) : Prop where
  jointlyMeasurable : AEStronglyMeasurable (Function.uncurry u) (μ.prod ν)
  slicesMemLp : ∀ᵐ t ∂μ, MemLp (u t) p ν
  normFinite : mixedELpNorm u q p μ ν < ∞

end AnalysisDefs.Analysis
