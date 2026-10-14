import LeanPrint.Export
import AnalysisDefs.Analysis.Differential
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Complete Sun heat statements as propositions

Source: `weiran-sun/pde` at `0ab5d79a0d7ad10deeb48b033c0025311214dc5c`.
Apache-2.0. These definitions translate the complete quantified statements;
they do not assert that the propositions hold.
-/

namespace AnalysisDefsTargets.Heat

open MeasureTheory Filter
open Real (exp)
open scoped Topology Real AnalysisDefs.RealSpaceTime

/-- The scalar Gaussian heat kernel with diffusivity `α`, in space-time order `x,t`. -/
@[tex "The Gaussian kernel", tex_notation r"K_{@α@}(@x@,@t@)"]
noncomputable def gaussianKernel (α x t : ℝ) : ℝ :=
  (1 / √(4 * π * α * t)) * exp (-(x ^ 2) / (4 * α * t))

/-- Convolution of the heat kernel with initial data on the real line. -/
@[tex "Evolution by convolution", tex_notation r"(K_{@α@} * @g@)(@x@,@t@)"]
noncomputable def gaussianConvolution (α : ℝ) (g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ y, gaussianKernel α (x - y) t * g y


/-- An integrable initial profile evolves by the heat equation at every positive time.
This definition records the complete source proposition; it does not supply a proof. -/
@[tex "The heat equation", tex_name r"\mathsf{HeatEquation}"]
def heat_from_convolution_heatKernel : Prop :=
  ∀ (α : ℝ) (g : ℝ → ℝ),
    let u := gaussianConvolution α g
    ∀ t : ℝ, 0 < α → 0 < t → Integrable g →
      ∀ x, ∂ₜ u x t = α * Δₓ u x t

/-- For bounded, continuous, integrable initial data, the solution converges
pointwise to the initial profile as time decreases to zero. This is a proposition definition. -/
@[tex "Recovery of the initial data", tex_name r"\mathsf{InitialTrace}"]
def heatKernel_IVP_limit_textbook : Prop :=
  ∀ (α : ℝ) (g : ℝ → ℝ),
    let u := gaussianConvolution α g
    ∀ x : ℝ,
      0 < α → (∃ B, ∀ y, |g y| ≤ B) → Continuous g → Integrable g →
        Tendsto (u x) (𝓝[>] (0 : ℝ)) (𝓝 (g x))

end AnalysisDefsTargets.Heat
