import AnalysisDefs.Geometry.Euclidean
import Mathlib.Topology.Sets.Opens

namespace AnalysisDefs

/-- An open spatial domain; no hidden connectedness or boundary regularity. -/
abbrev SpatialDomain (d : ℕ) := TopologicalSpace.Opens (Space d)
/-- An open space-time domain, which need not be a product. -/
abbrev SpaceTimeDomain (d : ℕ) := TopologicalSpace.Opens (SpaceTime d)

namespace Geometry
/-- Compact closure contained in the larger set. Openness is separate. -/
def IsCompactlyContained {X : Type*} [TopologicalSpace X] (U Ω : Set X) : Prop :=
  IsCompact (closure U) ∧ closure U ⊆ Ω
scoped infix:50 " ⋐ " => IsCompactlyContained
end Geometry
end AnalysisDefs
