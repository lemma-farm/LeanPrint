import AnalysisDefs.Geometry.Euclidean
import AnalysisDefs.Analysis.CoordinateDerivative
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Classical spatial and temporal calculus. Ordinary spatial ∇ and Δ are Mathlib's
operators. The subscripted operations freeze the other coordinate. These total
operators assert neither differentiability nor existence of a weak derivative. -/
noncomputable section
set_option autoImplicit false
namespace AnalysisDefs.Analysis
open SpaceTime
variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def spatialDerivative (u : SpaceTime d → F) (z : SpaceTime d) : Space d →L[ℝ] F :=
  fderiv ℝ (spaceSlice u z.t) z.x

/-- A spatial coordinate derivative, with time held fixed. The same indexed
coordinate operator works in every spatial dimension. -/
def spatialCoordinateDerivative (i : Fin d) (u : SpaceTime d → F)
    (z : SpaceTime d) : F :=
  coordinateDerivative i (spaceSlice u z.t) z.x

def timeDerivative (u : SpaceTime d → F) (z : SpaceTime d) : F :=
  fderiv ℝ (timeSlice u z.x) z.t 1

def spatialGradient (u : SpaceTime d → ℝ) (z : SpaceTime d) : Space d :=
  gradient (spaceSlice u z.t) z.x

def spatialDivergence (u : SpaceTime d → Space d) (z : SpaceTime d) : ℝ :=
  LinearMap.trace ℝ (Space d) (spatialDerivative u z).toLinearMap

def spatialLaplacian (u : SpaceTime d → F) (z : SpaceTime d) : F :=
  Laplacian.laplacian (spaceSlice u z.t) z.x

/-- Hilbert–Schmidt pairing on maps from a finite-dimensional real Hilbert space.
This is different from the operator norm squared used for general CLM Lp bounds. -/
def hilbertSchmidtPairing {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (A B : E →L[ℝ] G) : ℝ :=
  LinearMap.trace ℝ E (ContinuousLinearMap.adjoint A ∘L B).toLinearMap

scoped notation "⟪" A ", " B "⟫ₕₛ" => hilbertSchmidtPairing A B
scoped infixr:100 " ⊗ᵣ " => InnerProductSpace.rankOne ℝ
end AnalysisDefs.Analysis

namespace AnalysisDefs.SpaceTime
scoped notation "Dₓ" => Analysis.spatialDerivative
scoped notation "∇ₓ" => Analysis.spatialGradient
scoped notation "divₓ" => Analysis.spatialDivergence
scoped notation "Δₓ" => Analysis.spatialLaplacian
scoped notation "∂ₜ" => Analysis.timeDerivative
scoped notation "∂ₓ[" i "]" => Analysis.spatialCoordinateDerivative i
end AnalysisDefs.SpaceTime

/-! Scalar spatial coordinates, for fields written as `u x t`.
The separate scope avoids identifying the real line with `EuclideanSpace ℝ (Fin 1)`.
These operators also allow a normed-vector-space-valued field. -/
namespace AnalysisDefs.RealSpaceTime
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differentiate in time while holding the scalar spatial coordinate fixed. -/
def timeDerivative (u : ℝ → ℝ → F) (x t : ℝ) : F :=
  deriv (u x) t

/-- The one-dimensional spatial Laplacian: differentiate twice with time fixed.
Like `deriv`, this is a total operator; it asserts no differentiability. -/
def spatialLaplacian (u : ℝ → ℝ → F) (x t : ℝ) : F :=
  deriv^[2] (fun y => u y t) x

scoped notation "∂ₜ" => timeDerivative
scoped notation "Δₓ" => spatialLaplacian
end AnalysisDefs.RealSpaceTime
