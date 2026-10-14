import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Sets.Opens

/-! Point and domain localization of predicates. Neighborhood witnesses preserve
all constants and representatives selected by the predicate. -/
set_option autoImplicit false
namespace AnalysisDefs.Analysis

/-- Apply a predicate to one open neighborhood of the specified point.
The input may be a function, tuple of fields, or other mathematical data.
This does not assert a pointwise eventual condition or impose restriction laws. -/
def Near {X A : Type*} [TopologicalSpace X] (x : X)
    (P : A → TopologicalSpace.Opens X → Prop) (a : A) : Prop :=
  ∃ U : TopologicalSpace.Opens X, x ∈ U ∧ P a U

/-- The predicate holds near every point of a region, with each neighborhood
contained in that region. Constants or representatives may vary between witnesses.
This transformer returns the same data/open-region predicate shape as its input. -/
def LocallyOn {X A : Type*} [TopologicalSpace X]
    (P : A → TopologicalSpace.Opens X → Prop) (a : A)
    (Ω : TopologicalSpace.Opens X) : Prop :=
  ∀ x ∈ Ω, ∃ U : TopologicalSpace.Opens X, x ∈ U ∧ U ≤ Ω ∧ P a U

/-- Compact-interior localization: the class holds on every open subdomain with
compact closure contained in Ω. This universal size condition is distinct from
neighborhood localization; no equivalence for arbitrary classes is asserted. -/
def localize {X Y : Type*} [TopologicalSpace X]
    (Ω : Set X) (S : Set X → Set (X → Y)) : Set (X → Y) :=
  {u | ∀ U : Set X, IsOpen U → IsCompact (closure U) → closure U ⊆ Ω → u ∈ S U}

/-- The predicate holds on every compact subset of a region. Constants or
representatives chosen inside `P` may depend on the compact subset.

This accepts arbitrary sets and arbitrary data. It asserts no neighborhood
condition: equivalence with `LocallyOn` requires hypotheses on both the space
and the predicate. Unlike `localize`, the subsets themselves are compact. -/
def OnCompacts {X A : Type*} [TopologicalSpace X]
    (P : A → Set X → Prop) (a : A) (Ω : Set X) : Prop :=
  ∀ K : Set X, IsCompact K → K ⊆ Ω → P a K

scoped notation "Near[" x "] " P:arg => Near x P
scoped notation "Loc[" Ω "] " P:arg => fun a => LocallyOn P a Ω
scoped notation "OnCompacts[" Ω "] " P:arg => fun a => OnCompacts P a Ω

end AnalysisDefs.Analysis
