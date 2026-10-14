import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-! Derivatives of functions with disjoint closed supports have zero product.
This applies, for example, to localized Fourier fields and partitions into
separated regions. Smoothness is unnecessary for the totalized derivative. -/

namespace AnalysisDefs.Analysis
open Set

variable {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedRing F] [NormedSpace ℝ F]

/-- Any two derivative evaluations of functions with disjoint closed supports
have zero product, at arbitrary (and possibly different) derivative orders. -/
theorem iteratedFDeriv_mul_eq_zero_of_disjoint_tsupport {f g : D → F}
    (hs : Disjoint (tsupport f) (tsupport g))
    (i j : ℕ) (u : Fin i → D) (v : Fin j → D) (x : D) :
    iteratedFDeriv ℝ i f x u * iteratedFDeriv ℝ j g x v = 0 := by
  by_cases hx : x ∈ tsupport f
  · have hxg : x ∉ tsupport g := fun h => Set.disjoint_left.mp hs hx h
    have hz : iteratedFDeriv ℝ j g x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hxg (tsupport_iteratedFDeriv_subset j h))
    simp [hz]
  · have hz : iteratedFDeriv ℝ i f x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_iteratedFDeriv_subset i h))
    simp [hz]

end AnalysisDefs.Analysis
