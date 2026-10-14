import AnalysisDefs.Analysis.Holder
import Mathlib.Topology.ContinuousOn

set_option autoImplicit false

open MeasureTheory
open scoped AnalysisDefs.Analysis NNReal

namespace AnalysisDefsTests.Representative

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [MeasurableSpace X] (μ : Measure X) (U : Set X) (u : X → Y)
  (C α : ℝ≥0)

-- Continuous representatives, as used in elliptic regularity and temporal traces.
#check (rfl :
  (u ∈ AE[μ.restrict U] {v | ContinuousOn v U}) =
    (∃ v, v =ᵐ[μ.restrict U] u ∧ ContinuousOn v U))

-- Lipschitz representatives, as used for transport fields and geometric maps.
#check (rfl :
  (u ∈ AE[μ.restrict U] {v | LipschitzOnWith C v U}) =
    (∃ v, v =ᵐ[μ.restrict U] u ∧ LipschitzOnWith C v U))

-- The existing Hölder interface retains its exact representative convention.
#check (rfl :
  AnalysisDefs.Analysis.AEHolderOnWith C α u U μ =
    (u ∈ AE[μ.restrict U] {v | HolderOnWith C α v U}))

-- Intersect first when continuity and a prescribed value concern one witness.
variable (x₀ : X) (y₀ : Y)
#check (rfl :
  (u ∈ AE[μ.restrict U]
    ({v | ContinuousOn v U} ∩ {v | v x₀ = y₀})) =
    (∃ v, v =ᵐ[μ.restrict U] u ∧
      (ContinuousOn v U ∧ v x₀ = y₀)))

variable (Ω : TopologicalSpace.Opens X)

-- Direct domain predicates retain function-first, region-second arguments.
#check (rfl :
  AnalysisDefs.Analysis.HasAERepOn μ (fun v V => ContinuousOn v (V : Set X)) u Ω =
    (∃ v, v =ᵐ[μ.restrict (Ω : Set X)] u ∧ ContinuousOn v (Ω : Set X)))

-- Combining conditions first selects one representative for both.
#check (rfl :
  AnalysisDefs.Analysis.HasAERepOn μ
    (fun v V => ContinuousOn v (V : Set X) ∧ v x₀ = y₀) u Ω =
    (∃ v, v =ᵐ[μ.restrict (Ω : Set X)] u ∧
      (ContinuousOn v (Ω : Set X) ∧ v x₀ = y₀)))

-- Separate transformations allow separate witnesses, rather than a shared one.
#check (rfl :
  (AnalysisDefs.Analysis.HasAERepOn μ
      (fun v V => ContinuousOn v (V : Set X)) u Ω ∧
    AnalysisDefs.Analysis.HasAERepOn μ (fun v _ => v x₀ = y₀) u Ω) =
  ((∃ v, v =ᵐ[μ.restrict (Ω : Set X)] u ∧ ContinuousOn v (Ω : Set X)) ∧
    (∃ v, v =ᵐ[μ.restrict (Ω : Set X)] u ∧ v x₀ = y₀)))

end AnalysisDefsTests.Representative
