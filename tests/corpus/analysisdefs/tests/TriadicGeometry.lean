import AnalysisDefsTargets.upstream

open AnalysisDefs AnalysisDefs.Geometry

/-! The shared geometry preserves the former comparator definitions verbatim,
with its private zero-centred cube abbreviation expanded. These checks import
only the reusable definitions, never the Coarse De Giorgi comparator. -/

example {d : ℕ} (k : ℕ) (j : Fin d → Fin (3 ^ k)) :
    gridOffset k j = fun i => (j i : ℤ) - (((3 ^ k - 1) / 2 : ℕ) : ℤ) := rfl

example (d k : ℕ) :
    SimplexIndex d k = ((Fin d → Fin (3 ^ k)) × Equiv.Perm (Fin d)) := rfl

example {d : ℕ} (k : ℕ) (η : SimplexIndex d k) :
    simplexCell k η =
      openKuhnSimplex
        (WithLp.toLp 2 (fun i => (3 : ℝ) ^ (-(k : ℤ)) * (gridOffset k η.1 i : ℝ)))
        ((3 : ℝ) ^ (-(k : ℤ))) η.2 := rfl

example {d : ℕ} (k : ℕ) (j : Fin d → Fin (3 ^ k)) :
    triadicCube k j =
      {x | x - WithLp.toLp 2 (fun i => (3 : ℝ) ^ (-(k : ℤ)) * (gridOffset k j i : ℝ)) ∈
        openCube 0 ((3 : ℝ) ^ (-(k : ℤ)))} := rfl
