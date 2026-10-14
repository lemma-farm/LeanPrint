import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Power bounds and flatness for derivatives

These predicates describe asymptotic estimates along an explicit filter. The derivative is
Mathlib's total Fréchet derivative, with its operator norm. It is not the maximum of
coordinate derivatives through a given order.

`powerFlat` uses natural powers of `|q|`, so it applies to two-sided scales as well.
The constants may depend on the derivative and power orders, but not on the point along
the filter. These notions apply, for example, to asymptotic expansions at a boundary or
to smooth errors flat at a singular scale.
-/

noncomputable section
namespace AnalysisDefs.Analysis
open Filter

/-- The order-`m` Fréchet differential over the real scalars. -/
scoped notation "D^[" m "]" => iteratedFDeriv ℝ m

variable {D V : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Uniform bounds on every Fréchet derivative through order `m` on a set.
The bound need not be attained, and no smoothness is asserted. -/
def finiteDerivativeBound (m : ℕ) (f : D → V) (s : Set D) (C : ℝ) : Prop :=
  ∀ n ≤ m, ∀ x ∈ s, ‖D^[n] f x‖ ≤ C

/-- A scalar function is flat relative to a scale when it is bounded by every
natural power of that scale. No smoothness or positivity of the scale is assumed. -/
def powerFlat {α : Type*} (l : Filter α) (q f : α → ℝ) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in l, |f x| ≤ C * |q x| ^ n

/-- Every Fréchet derivative is flat relative to the scale. Smoothness, when needed,
is a separate hypothesis rather than part of this quantitative predicate. -/
def allDerivativesPowerFlat (l : Filter D) (q : D → ℝ) (f : D → V) : Prop :=
  ∀ m : ℕ, powerFlat l q (fun x => ‖D^[m] f x‖)

end AnalysisDefs.Analysis
