import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Matrices of integral pairings

Moment constraints and finite-dimensional testing produce rectangular matrices
whose entries are integrals of a test function against a weighted trial function.
The measure and both families are explicit; no positivity, square shape, or
invertibility is part of the definition.

The pairing is bilinear: complex conjugation, when required for a Gram matrix,
must be included in one of the two families. Integrals use Mathlib's totalized
Bochner integral, so analytical claims require separate integrability hypotheses.
-/

noncomputable section
namespace AnalysisDefs.Analysis
open MeasureTheory

/-- The matrix of bilinear integral pairings of two scalar function families.
Rows and columns may have different index types. -/
def integralPairingMatrix {X ι κ 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) (f : ι → X → 𝕜) (g : κ → X → 𝕜) : Matrix ι κ 𝕜 :=
  fun i j => ∫ x, f i x * g j x ∂μ

@[simp] theorem integralPairingMatrix_apply
    {X ι κ 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) (f : ι → X → 𝕜) (g : κ → X → 𝕜) (i : ι) (j : κ) :
    integralPairingMatrix μ f g i j = ∫ x, f i x * g j x ∂μ := rfl

end AnalysisDefs.Analysis
