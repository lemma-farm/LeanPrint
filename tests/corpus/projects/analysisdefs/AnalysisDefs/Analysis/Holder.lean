import Mathlib.Topology.MetricSpace.HolderNorm
import AnalysisDefs.Analysis.Representative

/-! Hölder norms of a.e. representatives on a set. For Hölder continuity on a
set, use Mathlib's `HolderOnWith C γ u U` directly. Neighbourhood localization
is supplied independently by `AnalysisDefs.Analysis.Near` in `Analysis.Local`.
The ambient metric is explicit through its type; ordinary and parabolic metrics
are not identified here. Regular points and singular sets belong to applications. -/
noncomputable section
set_option autoImplicit false
namespace AnalysisDefs.Analysis
open MeasureTheory
open scoped ENNReal NNReal

/-- A representative of `u` modulo `μ`-a.e. equality on `U` is Hölder on `U`
with constant `C` and exponent `γ`. The single representative satisfies the
estimate for every pair of points of `U`; this is not an a.e.-pairwise estimate.
No boundedness or attainment of an infimal norm is asserted. -/
def AEHolderOnWith {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    [MeasurableSpace X] (C γ : ℝ≥0) (u : X → Y) (U : Set X) (μ : Measure X) : Prop :=
  u ∈ aeClosure (μ.restrict U) {v | HolderOnWith C γ v U}

/-- Infimum of supremum-plus-Hölder seminorm over all a.e. representatives. -/
def aeHolderNormOn {X Y : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    [SeminormedAddCommGroup Y] (U : Set X) (g : X → Y) (γ : ℝ≥0)
    (μ : Measure X) : ℝ≥0∞ :=
  ⨅ (w : X → Y) (_ : w =ᵐ[μ.restrict U] g),
    (⨆ x : U, ‖w x‖ₑ) + eHolderNorm γ (U.domRestrict w)

end AnalysisDefs.Analysis
