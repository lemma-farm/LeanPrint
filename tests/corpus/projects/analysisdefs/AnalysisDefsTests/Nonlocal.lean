import AnalysisDefs.Analysis.Interaction
import AnalysisDefs.Geometry.Euclidean
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Statement fixtures, not analytic theorems. Fractional kernels and finite-range
weights are client data. The diagonal convention is explicit even when a
particular measure makes the diagonal negligible. -/
noncomputable section
set_option autoImplicit false
namespace AnalysisDefsTests.Nonlocal
open AnalysisDefs AnalysisDefs.Analysis MeasureTheory
open scoped ENNReal AnalysisDefs.Analysis

/-- `c / |x-y|^(d+2s)` off the diagonal, zero on it.
The intended fractional client separately assumes `0 < s < 1` and `0 < c`.
No universal normalization constant is chosen. -/
def fractionalKernel (d : ℕ) (s c : ℝ) : Space d × Space d → ENNReal :=
  fun p => if p.1 = p.2 then 0 else
    ENNReal.ofReal (c / Real.rpow (dist p.1 p.2) ((d : ℝ) + 2 * s))

/-- Regional interactions count ordered pairs in `Ω × Ω`. -/
def regionalFractionalEnergy {d : ℕ} (Ω : Set (Space d)) (s c : ℝ)
    (u : Space d → ℝ) : ENNReal :=
  interactionEnergy volume (fractionalKernel d s c) (Ω ×ˢ Ω) u

/-- Exterior-coupled interactions include exactly pairs with at least one endpoint in `Ω`.
The core supplies the conventional factor of one half. -/
def exteriorFractionalEnergy {d : ℕ} (Ω : Set (Space d)) (s c : ℝ)
    (u : Space d → ℝ) : ENNReal :=
  interactionEnergy volume (fractionalKernel d s c)
    ((Prod.fst ⁻¹' Ω) ∪ (Prod.snd ⁻¹' Ω)) u

/-- A class of finite-energy states with prescribed exterior values.
This is an ordinary intersection of a measurability class, an energy sublevel,
and an exterior a.e. equality class; it carries no boundary trace assertion. -/
def exteriorAdmissible {d : ℕ} (Ω : Set (Space d)) (s c : ℝ)
    (g : Space d → ℝ) : Set (Space d → ℝ) :=
  {u | AEStronglyMeasurable u volume} ∩
  (exteriorFractionalEnergy Ω s c ⁻¹' Set.Iio (∞ : ENNReal)) ∩
  {u | u =ᵐ[volume.restrict Ωᶜ] g}

/-- A distinct finite-range interaction client with freely supplied nonnegative weight.
Symmetry and measurability of `w`, and positivity of `radius`, remain explicit
assumptions in any subsequent analytical statement. -/
def finiteRangeKernel {d : ℕ} (radius : ℝ)
    (w : Space d × Space d → ENNReal) : Space d × Space d → ENNReal :=
  fun p => if dist p.1 p.2 < radius then w p else 0

def finiteRangeEnergy {d : ℕ} (μ : Measure (Space d)) (radius : ℝ)
    (w : Space d × Space d → ENNReal) (u : Space d → Space d) : ENNReal :=
  ℰ[μ, finiteRangeKernel radius w, Set.univ] u

/-- Empty pair regions and constant states still have the displayed integral semantics;
there is no hidden coercion from infinite energy to zero real energy. -/
def emptyRegionEnergy {d : ℕ} (u : Space d → ℝ) : ENNReal :=
  interactionEnergy volume (fractionalKernel d (1 / 2) 1) ∅ u

end AnalysisDefsTests.Nonlocal
