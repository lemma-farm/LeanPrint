import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.EMetricSpace.Defs

/-! Squared-distance interactions on an explicit region of ordered pairs.
The extended integral retains infinite energy. Measurability of the state,
kernel and region, and symmetry of the kernel, are separate assumptions.
The factor of one half counts symmetric ordered interactions once.
There is no implicit exterior condition. -/
noncomputable section
set_option autoImplicit false
namespace AnalysisDefs.Analysis
open MeasureTheory

/-- Kernel-weighted squared distance over `R`, with product measure `μ.prod μ`.
For normed targets, `edist` is the extended version of the norm of the difference.
The formula exists without measurable data, but analytic uses must supply their
measurability assumptions separately. Ordered pairs are counted as specified by
`R`, with the conventional factor of one half; symmetry is not assumed.
For a general metric target this is squared-distance energy, not a claim
that the functional is a quadratic form. -/
def interactionEnergy {X F : Type*} [MeasurableSpace X] [EMetricSpace F]
    (μ : Measure X) (K : X × X → ENNReal) (R : Set (X × X)) (u : X → F) : ENNReal :=
  (2 : ENNReal)⁻¹ * ∫⁻ p in R, K p * edist (u p.1) (u p.2) ^ 2 ∂(μ.prod μ)

/-- Squared-distance interaction; measure, kernel and ordered-pair region are explicit. -/
scoped notation "ℰ[" μ ", " K ", " R "] " u => interactionEnergy μ K R u

end AnalysisDefs.Analysis
