import AnalysisDefsTargets.upstream

open AnalysisDefs AnalysisDefs.Geometry

-- The absolute-value presentations preserve the original sets for every side
-- length, including zero and negative values; no positivity hypothesis is added.
example {d : ℕ} (z : Space d) (ℓ : ℝ) :
    openCube z ℓ = {x | ∀ i, -(ℓ / 2) < x i - z i ∧ x i - z i < ℓ / 2} := by
  ext x
  simp only [openCube, Set.mem_ofPred_eq, abs_lt]

example {d : ℕ} (z : Space d) (ℓ : ℝ) (π : Equiv.Perm (Fin d)) :
    openKuhnSimplex z ℓ π =
      {x | ∃ y : Space d, x = z + ℓ • y ∧
        (∀ i, (-(1 / 2)) < y i ∧ y i < 1 / 2) ∧
        (∀ i j : Fin d, i < j → y (π i) < y (π j))} := by
  ext x
  simp only [openKuhnSimplex, Set.mem_ofPred_eq, abs_lt]
