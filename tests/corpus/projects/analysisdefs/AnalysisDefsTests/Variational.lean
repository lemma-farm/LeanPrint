import AnalysisDefs.Analysis.Variational
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Order.Filter.Extr
import Mathlib.Basic.ENNReal.Basic

/-! Prospective variational statements on actual normed spaces and operators.
The supplied boundary operator is not claimed to be a constructed Sobolev trace.
These clients assert neither existence nor equivalence with minimization. -/

set_option autoImplicit false

namespace AnalysisDefsTests.Variational

open scoped AnalysisDefs.Analysis.Variational ENNReal

variable {V Z : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Prescribed boundary observations select trials; homogeneous observations
select tests. A nonlinear operator can use the same separation. -/
def dirichlet (T : V →L[ℝ] Z) (g : V)
    (A : V → V →L[ℝ] ℝ) (ℓ : V →L[ℝ] ℝ) (u : V) : Prop :=
  u ∈ T ⁻¹' {T g} ∧
    (A u).comp T.ker.subtypeL = ℓ.comp T.ker.subtypeL

/-- Enlarged tests retain the boundary load through the supplied test operator. -/
def neumann (T : V →L[ℝ] Z) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (ℓ : V →L[ℝ] ℝ) (h : Z →L[ℝ] ℝ) (u : V) : Prop :=
  B u = ℓ + h.comp T

/-- A bounded boundary form contributes to the residual on all tests. -/
def robin (T : V →L[ℝ] Z) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (b : Z →L[ℝ] Z →L[ℝ] ℝ)
    (ℓ : V →L[ℝ] ℝ) (h : Z →L[ℝ] ℝ) (u : V) : Prop :=
  B u + (b (T u)).comp T = ℓ + h.comp T

/-- An actual observation map imposes an obstacle separately from boundary data.
For a.e. obstacles the observation target can be an ordered function quotient;
this definition does not choose or construct that realization. -/
def obstacle {Y : Type*} [Preorder Y] (T : V →L[ℝ] Z) (g : V)
    (observation : V → Y) (ψ : Y)
    (A : V → V →L[ℝ] ℝ) (ℓ : V →L[ℝ] ℝ) (u : V) : Prop :=
  u ∈ VI((T ⁻¹' {T g}) ∩ (observation ⁻¹' {w | ψ ≤ w}), A, ℓ)

/-- Unilateral elastic contact uses a supplied strain map and elastic form.
The ordered gap observation imposes nonpenetration; it is independent of strain.
This is an abstract mechanical realization, not a constructed PDE trace. -/
def elasticContact {Y : Type*} [Preorder Y]
    (strain : V →L[ℝ] Z) (elasticity : Z →L[ℝ] Z →L[ℝ] ℝ)
    (gap : V → Y) (clearance : Y) (ℓ : V →L[ℝ] ℝ) (u : V) : Prop :=
  u ∈ VI(gap ⁻¹' {w | w ≤ clearance},
    (fun v => (elasticity (strain v)).comp strain), ℓ)

/-- Constrained nonlinear energy minimization reuses ordinary order minima.
Membership must be included because `IsMinOn` alone does not supply it. -/
def constrainedMinimum (J : V → ℝ≥0∞) (K : Set V) (u : V) : Prop :=
  u ∈ K ∧ J u < ⊤ ∧ IsMinOn J K u

end AnalysisDefsTests.Variational
