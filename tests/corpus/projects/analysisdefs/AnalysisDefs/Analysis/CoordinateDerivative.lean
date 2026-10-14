import AnalysisDefs.Geometry.Euclidean
import AnalysisDefs.Analysis.DirectionalDerivative

/-! Coordinate differentiation in a Euclidean space with any finite index type.
The coordinate vectors are Mathlib's `EuclideanSpace.single i 1`. In particular,
this API does not identify the real line with one-dimensional Euclidean space.
Like `fderiv`, these are total operators, not differentiability assertions. -/

noncomputable section
namespace AnalysisDefs.Analysis

variable {ι F : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The differential evaluated on the positive `i`th coordinate vector.
The index is part of the operation, in every dimension and for any codomain. -/
def coordinateDerivative (i : ι) (f : EuclideanSpace ℝ ι → F)
    (x : EuclideanSpace ℝ ι) : F :=
  directionalDerivative (EuclideanSpace.single i 1) f x

scoped notation "∂[" i "]" => coordinateDerivative i

end AnalysisDefs.Analysis
