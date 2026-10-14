import AnalysisDefsTargets.upstream

open AnalysisDefs.Analysis MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

-- Neither definition requires decidable equality or classical instances.
example {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (A : X → Matrix ι ι ℝ) (G : X → EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  quadraticEnergy μ A G
example {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (lam Λ : ℝ) (A : X → Matrix ι ι ℝ) : Prop :=
  HasSymmetricEllipticityBounds μ lam Λ A

-- With the old API's equality assumption available, the old and new bodies
-- are definitionally equal: no mathematical theorem or simplification is used.
example {X ι : Type*} [MeasurableSpace X] [Fintype ι] [DecidableEq ι]
    (μ : Measure X) (A : X → Matrix ι ι ℝ) (G : X → EuclideanSpace ℝ ι) :
    quadraticEnergy μ A G =
      ∫⁻ x, ENNReal.ofReal (⟪G x, (A x).toEuclideanLin (G x)⟫_ℝ) ∂μ := rfl
example {X ι : Type*} [MeasurableSpace X] [Fintype ι] [DecidableEq ι]
    (μ : Measure X) (lam Λ : ℝ) (A : X → Matrix ι ι ℝ) :
    HasSymmetricEllipticityBounds μ lam Λ A =
      (∀ᵐ x ∂μ, (A x).IsHermitian ∧ ∀ ξ : EuclideanSpace ℝ ι,
        lam * ⟪ξ, ξ⟫_ℝ ≤ ⟪ξ, (A x).toEuclideanLin ξ⟫_ℝ ∧
        ⟪ξ, (A x).toEuclideanLin ξ⟫_ℝ ≤ Λ * ⟪ξ, ξ⟫_ℝ) := rfl
