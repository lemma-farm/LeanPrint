import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! Uniform finite-order sizes in a distinguished real parameter.

The family index and the set of spatial labels are independent of the parameter
set. Derivatives are taken within that parameter set, including its endpoints.
The maximum convention includes every derivative order from zero through `k`
and every component; it is not a sum of component sizes.

These definitions use the conditional supremum in `ℝ`. They represent the usual
finite C^k size when the displayed derivative values are bounded. For unbounded
families `sSup` in `ℝ` is zero; no normed-space instance or finiteness assertion is
implied. Smoothness and boundedness are separate hypotheses.
-/

noncomputable section
namespace AnalysisDefs.Analysis

/-- Values used in the uniform, maximum-component parameter C^k size.
The inserted zero fixes the value for an empty family or empty domain. -/
def parameterJetValues {ι : Type*} (k : ℕ) (S J : Set ℝ)
    (f : ι → ℝ → ℝ → ℝ) : Set ℝ :=
  {z | z = 0 ∨ ∃ i X, X ∈ S ∧ ∃ n, n ≤ k ∧ ∃ η, η ∈ J ∧
    z = ‖iteratedFDerivWithin ℝ n (f i X) J η‖}

/-- Uniform maximum of the within-parameter derivatives through order `k`.
Use this real-valued size with a boundedness hypothesis on `parameterJetValues`. -/
def parameterCkSize {ι : Type*} (k : ℕ) (S J : Set ℝ)
    (f : ι → ℝ → ℝ → ℝ) : ℝ :=
  sSup (parameterJetValues k S J f)

end AnalysisDefs.Analysis

namespace AnalysisDefs.Analysis

/-- On a bounded family the real-valued C^k size is exactly the common bound
for every component and every parameter derivative through order `k`. -/
theorem parameterCkSize_le_iff {ι : Type*} {k : ℕ} {S J : Set ℝ}
    {f : ι → ℝ → ℝ → ℝ} {B : ℝ}
    (hbounded : BddAbove (parameterJetValues k S J f)) (hB : 0 ≤ B) :
    parameterCkSize k S J f ≤ B ↔
      ∀ i X, X ∈ S → ∀ n ≤ k, ∀ η ∈ J,
        ‖iteratedFDerivWithin ℝ n (f i X) J η‖ ≤ B := by
  constructor
  · intro h i X hX n hn η hη
    exact (le_csSup hbounded (Or.inr ⟨i, X, hX, n, hn, η, hη, rfl⟩)).trans h
  · intro h
    change sSup (parameterJetValues k S J f) ≤ B
    refine csSup_le (s := parameterJetValues k S J f) ⟨0, Or.inl rfl⟩ ?_
    rintro z (rfl | ⟨i, X, hX, n, hn, η, hη, rfl⟩)
    · exact hB
    · exact h i X hX n hn η hη

end AnalysisDefs.Analysis
