import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Integrals and averages of periodic scalar functions on their universal cover.
The formulas are total and make sense without periodicity. A primitive of a periodic
function is periodic only when that function has zero integral over a period. -/

noncomputable section
namespace AnalysisDefs.Analysis
open MeasureTheory

/-- The scalar average over the oriented interval from zero to the period `T`.
For the usual periodic mean one assumes `0 < T`; at `T = 0` this total formula is zero. -/
def periodAverage (T : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..T, f θ) / T

/-- The primitive normalized to vanish at the origin. No differentiability or
integrability assertion is built into this total interval integral. -/
def integralPrimitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E) (x : ℝ) : E := ∫ t in (0 : ℝ)..x, f t

/-- The unit-period primitive with its average subtracted. For an integrable
unit-periodic input of zero mean, this is a unit-periodic integral of zero mean.
Its derivative agrees with the input almost everywhere; continuity gives pointwise agreement. -/
def centeredUnitPrimitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E) (x : ℝ) : E :=
  integralPrimitive f x - ∫ t in (0 : ℝ)..1, integralPrimitive f t

scoped notation "⟨" f "⟩_[" T "]" => periodAverage T f
scoped notation "𝓘₀" => integralPrimitive
scoped notation "𝓘₀₀" => centeredUnitPrimitive

end AnalysisDefs.Analysis
