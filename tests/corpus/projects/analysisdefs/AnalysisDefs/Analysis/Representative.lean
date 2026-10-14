import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Sets.Opens

/-! Classes of functions admitting a good representative modulo a measure. -/

set_option autoImplicit false

namespace AnalysisDefs.Analysis

/-- Saturation of a function class under almost-everywhere equality.
The witness belongs to the whole class, so intersecting classes before taking
this closure asks for one representative satisfying all their conditions.
The measure can be restricted to a region. No measurability is imposed beyond
what the selected class itself requires. -/
def aeClosure {X Y : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (C : Set (X → Y)) : Set (X → Y) :=
  {u | ∃ v, v =ᵐ[μ] u ∧ v ∈ C}

scoped notation "AE[" μ "] " C:arg => aeClosure μ C

/-- A representative of `f` on an open region satisfies the selected predicate.
The predicate receives the same representative and region in every condition.
Neither measurability nor restriction stability is required to state it. -/
def HasAERepOn {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : MeasureTheory.Measure X)
    (P : (X → Y) → TopologicalSpace.Opens X → Prop)
    (f : X → Y) (Ω : TopologicalSpace.Opens X) : Prop :=
  f ∈ aeClosure (μ.restrict (Ω : Set X)) {g | P g Ω}

end AnalysisDefs.Analysis
