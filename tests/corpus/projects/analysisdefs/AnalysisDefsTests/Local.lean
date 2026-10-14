import AnalysisDefs.Analysis.Local
import AnalysisDefs.Analysis.Holder
import AnalysisDefs.Analysis.Representative

/-! Direct composition of ordinary predicates: constants, neighborhoods and
representatives retain their quantifier order. These are statement fixtures. -/
set_option autoImplicit false
namespace AnalysisDefsTests.Local
open AnalysisDefs.Analysis MeasureTheory
open scoped NNReal AnalysisDefs.Analysis

/-- Hölder control with its constant fixed before choosing the neighborhood. -/
def holderNear {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (C α : ℝ≥0) (u : X → Y) (x : X) : Prop :=
  Near x (fun v U => HolderOnWith C α v U) u

/-- Relative control can include boundary points. The original set membership
and intersection convention are explicit and unchanged. -/
def holderNearWithin {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (C α : ℝ≥0) (u : X → Y) (Ω : Set X) (x : X) : Prop :=
  x ∈ Ω ∧ Near x (fun v U => HolderOnWith C α v ((U : Set X) ∩ Ω)) u

/-- The data need not carry normed or measurable structure. -/
def injectiveNear {X Y : Type*} [TopologicalSpace X] (f : X → Y) (x : X) : Prop :=
  Near x (fun g U => Set.InjOn g U) f

/-- One Hölder representative on one neighborhood, by composition alone. -/
def aeHolderNear {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    [MeasurableSpace X] (C α : ℝ≥0) (u : X → Y) (x : X) (μ : Measure X) : Prop :=
  (Near[x] (HasAERepOn μ (fun v U => HolderOnWith C α v U))) u

/-- Ordinary continuity is an input predicate, without a replacement class. -/
def locallyContinuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (Ω : TopologicalSpace.Opens X) (u : X → Y) : Prop :=
  LocallyOn (fun v U => ContinuousOn v U) u Ω

/-- The constant is fixed globally. -/
def locallyHolderFixed {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (C α : ℝ≥0) (Ω : TopologicalSpace.Opens X) (u : X → Y) : Prop :=
  LocallyOn (fun v U => HolderOnWith C α v U) u Ω

/-- Each neighborhood may choose a different constant. -/
def locallyHolderVariable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (α : ℝ≥0) (Ω : TopologicalSpace.Opens X) (u : X → Y) : Prop :=
  LocallyOn (fun v U => ∃ C : ℝ≥0, HolderOnWith C α v U) u Ω

/-- Conjoin before localization to request both estimates on one neighborhood. -/
def commonHolderNeighborhood {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (C α D β : ℝ≥0) (Ω : TopologicalSpace.Opens X) (u : X → Y) : Prop :=
  LocallyOn (fun v U => HolderOnWith C α v U ∧ HolderOnWith D β v U) u Ω

/-- One representative on Ω satisfies the localized predicate. -/
def aeOfLocal {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (P : (X → Y) → TopologicalSpace.Opens X → Prop)
    (Ω : TopologicalSpace.Opens X) (μ : Measure X) (u : X → Y) : Prop :=
  HasAERepOn μ (LocallyOn P) u Ω

/-- Local witnesses may select different representatives. No commutation with
`aeOfLocal` or gluing theorem is asserted. -/
def localOfAE {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (P : (X → Y) → TopologicalSpace.Opens X → Prop)
    (Ω : TopologicalSpace.Opens X) (μ : Measure X) (u : X → Y) : Prop :=
  LocallyOn (HasAERepOn μ P) u Ω

/-- One global representative satisfies both predicates on a common neighborhood
at each point. The conjunction precedes both transformers. -/
def commonRepresentativeAndNeighborhood {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X]
    (P Q : (X → Y) → TopologicalSpace.Opens X → Prop)
    (Ω : TopologicalSpace.Opens X) (μ : Measure X) (u : X → Y) : Prop :=
  HasAERepOn μ (LocallyOn (fun v U => P v U ∧ Q v U)) u Ω

/-- Exercise localized notation as an ordinary function predicate. -/
def holderLocalNotation {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (C α : ℝ≥0) (Ω : TopologicalSpace.Opens X) (u : X → Y) : Prop :=
  (Loc[Ω] (fun v U => HolderOnWith C α v U)) u

/-- Exercise the point-neighborhood and a.e. transformers together. -/
def aeHolderPointNotation {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    [MeasurableSpace X] (C α : ℝ≥0) (x : X) (μ : Measure X) (u : X → Y) : Prop :=
  (Near[x] (HasAERepOn μ (fun v U => HolderOnWith C α v U))) u

/-! Essential bounds: the bound is chosen before the a.e. quantifier, but
after the neighborhood or compact set. No measurability of the field is added. -/

/-- Neighborhood-local essential upper bounds using the existing localizer. -/
def neighborhoodEssentialUpperBound {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (Ω : TopologicalSpace.Opens X) (μ : Measure X)
    (u : X → ℝ) : Prop :=
  (Loc[Ω] (fun v U => (ae (μ.restrict U)).IsBoundedUnder (· ≤ ·) v)) u

/-- The compact-set convention in the Coarse De Giorgi comparator. -/
def compactEssentialUpperBound {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (V : Set X) (μ : Measure X) (u : X → ℝ) : Prop :=
  (OnCompacts[V] (fun v K => (ae (μ.restrict K)).IsBoundedUnder (· ≤ ·) v)) u

-- Exact source quantifiers, including a possibly different bound for each K.
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  (V : Set X) (μ : Measure X) (u : X → ℝ) in
#check (rfl : compactEssentialUpperBound V μ u =
  (∀ K : Set X, IsCompact K → K ⊆ V →
    ∃ M : ℝ, ∀ᵐ x ∂μ.restrict K, u x ≤ M))

/-- Norm bounds work for vector fields, without changing the localizer. -/
def compactEssentialNormBound {X F : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [NormedAddCommGroup F]
    (V : Set X) (μ : Measure X) (u : X → F) : Prop :=
  (OnCompacts[V] (fun v K =>
    (ae (μ.restrict K)).IsBoundedUnder (· ≤ ·) (fun x => ‖v x‖))) u

/-- One bounded representative per compact set, using the existing AE mixin.
This explicitly selects representatives; pointwise a.e. bounds above do not. -/
def compactBoundedRepresentative {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (V : Set X) (μ : Measure X) (u : X → ℝ) : Prop :=
  (OnCompacts[V] (fun v K =>
    v ∈ AE[μ.restrict K] {w | BddAbove (Set.range w)})) u

-- Independent use on paired data: a common constant controls both fields on K.
variable {X : Type*} [TopologicalSpace X]
  (V : Set X) (u v : X → ℝ) in
#check (rfl :
  ((OnCompacts[V] (fun (p : (X → ℝ) × (X → ℝ)) K =>
    ∃ M : ℝ, ∀ x ∈ K, p.1 x ≤ M ∧ p.2 x ≤ M)) (u, v)) =
  (∀ K : Set X, IsCompact K → K ⊆ V →
    ∃ M : ℝ, ∀ x ∈ K, u x ≤ M ∧ v x ≤ M))

-- Compact-set continuity needs neither order nor measure structure.
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (V : Set X) (u : X → Y) in
#check ((OnCompacts[V] (fun v K => ContinuousOn v K)) u : Prop)

end AnalysisDefsTests.Local
