import AnalysisDefs.Analysis.CoordinateDerivative
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Integral energies with their exact real-valued convention. These definitions
use the Bochner integral, including its value zero for nonintegrable functions.
The square-root energy agrees with the ordinary L² norm on square-integrable
functions; it is not a norm on the set of all functions. -/

noncomputable section
namespace AnalysisDefs.Analysis
open MeasureTheory
open scoped BigOperators

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]

/-- The real integral of the squared norm. No integrability is built into the
definition; norm and finite-energy interpretations require it separately. -/
def squaredL2Integral (μ : Measure X) (f : X → E) : ℝ :=
  ∫ x, ‖f x‖ ^ 2 ∂μ

/-- The square root of the real squared-norm integral, with the same
totalization convention as `squaredL2Integral`. -/
def sqrtSquaredL2Integral (μ : Measure X) (f : X → E) : ℝ :=
  Real.sqrt (squaredL2Integral μ f)

section Euclidean
variable {ι F : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Coordinate Dirichlet energy with Euclidean volume. For Hilbert-valued
smooth fields this uses the Hilbert–Schmidt differential, not its operator
norm. The coordinate index and codomain remain arbitrary. -/
def coordinateDirichletEnergy (f : EuclideanSpace ℝ ι → F) : ℝ :=
  ∑ i, squaredL2Integral volume (coordinateDerivative i f)

end Euclidean
end AnalysisDefs.Analysis
