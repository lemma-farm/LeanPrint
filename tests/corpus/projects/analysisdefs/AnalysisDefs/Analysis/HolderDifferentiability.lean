import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Topology.Sets.Opens

/-! Pairwise Hölder differentiability on open regions of a normed space.

Mathlib's `ContDiffPointwiseHolderAt` controls the kth differential relative to
one anchor. Here the Hölder estimate compares every pair in the region.
The usual C^{k,α} convention has 0 < α ≤ 1; α = 1 is Lipschitz regularity of
the kth differential. All nonnegative exponents are allowed without truncation.
At α = 0, this convention retains C^k regularity and additionally requires
bounded pairwise oscillation of the kth differential. -/
noncomputable section
set_option autoImplicit false

namespace AnalysisDefs.Analysis

open scoped NNReal

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- C^{k,α} on an open region: C^k regularity and a finite Hölder constant
for the kth Fréchet differential. For k = 0 and positive α this is ordinary
Hölder regularity. Differentiation takes place in the ambient normed space. -/
def CkAlphaOn (k : ℕ) (α : ℝ≥0) (f : E → F)
    (Ω : TopologicalSpace.Opens E) : Prop :=
  ContDiffOn ℝ k f (Ω : Set E) ∧
    ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDeriv ℝ k f) (Ω : Set E)

end AnalysisDefs.Analysis
