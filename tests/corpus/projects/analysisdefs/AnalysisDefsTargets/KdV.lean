import AnalysisDefs.Analysis.SpaceTime
import LeanPrint.Export
import AnalysisDefs.Analysis.Sobolev
import AnalysisDefs.Analysis.SchwartzFunctions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Non-dispersive KdV solutions are multi-solitons

Comparator for Xavier Friederich, *Non dispersive solutions of the generalized
KdV equations are typically multi-solitons*, Ann. Inst. H. Poincaré C (2021).
Source: https://arxiv.org/pdf/2007.01577v1, Theorem 1.8 (page 4), with
Definition 1.2 and the profiles in (1.1) (page 2).

The normalization is ∂ₜu + ∂ₓ(∂ₓ²u + u²) = 0. Spatial coordinates use
one-dimensional Euclidean space; time is the second coordinate. The global
solution class realizes C(ℝ; H¹) through ambient representatives and a supplied
weak spatial differential. Initial data are identified almost everywhere.
No classical regularity or persistence of Schwartz regularity is assumed.
The H¹ distributional interpretation uses the usual unconditional uniqueness
convention for the KdV Cauchy problem; no equivalence proof is supplied.

All propositions below are definitions, without assertions of truth or proofs.
The Sobolev size and coordinate calculus use the shared mathematical library.
-/

open Filter MeasureTheory Set
open AnalysisDefs AnalysisDefs.Analysis
open scoped ENNReal Topology AnalysisDefs.SpaceTime

set_option autoImplicit false

noncomputable section

namespace AnalysisDefsTargets.KdV

/-! ## Solution data and energy regularity -/

/-- A field together with its chosen weak spatial differential at every time.
Energy regularity and the evolution equation are separate conditions. -/
structure KdVData where
  u : SpaceTime 1 → ℝ
  Dxu : SpaceTime 1 → (Space 1 →L[ℝ] ℝ)
  weakDerivative : ∀ t : ℝ,
    HasWeakDerivativeOn univ (SpaceTime.spaceSlice u t) (SpaceTime.spaceSlice Dxu t)

attribute [tex_name r"u"] KdVData.u
attribute [tex_name r"D_xu"] KdVData.Dxu

/-- A strongly continuous H¹ trajectory. Joint measurability makes the
space-time field an admissible representative for the distributional equation. -/
@[tex_notation r"@data@\text{ has }H^1\text{ regularity}"]
structure HasH1Regularity (data : KdVData) : Prop
  unpack data as ⟨u, Dₓu, _⟩
where
  jointlyMeasurable : AEStronglyMeasurable u volume
  functionMemLp : ∀ t : ℝ, MemLp (SpaceTime.spaceSlice u t) 2 volume
  derivativeMemLp : ∀ t : ℝ, MemLp (SpaceTime.spaceSlice Dₓu t) 2 volume
  timeContinuous :
    ∀ t : ℝ,
    Tendsto (fun s => h1Norm
      (SpaceTime.spaceSlice u s - SpaceTime.spaceSlice u t)) (𝓝 t) (𝓝 0)

/-- The KdV equation tested against smooth compactly supported functions.
All derivatives fall on the test function, including its third spatial
derivative. Analytic regularity belongs to the preceding layer. -/
@[tex_notation r"@u@\text{ solves the KdV equation distributionally}"]
def SolvesDistributionalKdV (u : SpaceTime 1 → ℝ) : Prop :=
  ∀ φ ∈ TestFunctions Set.univ ℝ,
    (∫ z : SpaceTime 1,
      u z * ∂ₜ φ z + u z * ∂ₓ[0] (Δₓ φ) z + (u z) ^ 2 * ∂ₓ[0] φ z) = 0

/-- A global H¹ solution of the normalized KdV equation. -/
@[tex_name r"\mathcal S_{\mathrm{KdV}}^{1}"]
structure H1Solution extends KdVData where
  regularity : HasH1Regularity toKdVData
  equation : SolvesDistributionalKdV u

attribute [tex_name r"\mathit{data}"] H1Solution.toKdVData

/-! ## Soliton profiles and asymptotics -/

/-- The KdV profile Q_c(x) = (3c/2) sech²(√c x/2), with positive c used below. -/
@[tex_name r"Q"]
def solitonProfile (c : ℝ) (x : Space 1) : ℝ :=
  (3 * c / 2) / (Real.cosh (Real.sqrt c / 2 * x 0)) ^ 2

/-- The sum of finitely many travelling solitons, with speeds cᵢ and phases aᵢ.
The index set [N] consists of the integers from 0 through N - 1. -/
@[tex_name r"R"]
def solitonSum {N : ℕ} (c a : Fin N → ℝ) (z : SpaceTime 1) : ℝ :=
  unpack z as ⟨x, t⟩ in
  ∑ i, solitonProfile (c i) (x - (c i * t + a i) • e[0])

/-- Definition 1.2 for a global solution, evaluated at either time infinity.
The family is nonempty with strictly ordered positive speeds. Convergence is
measured by the intrinsic H¹ norm of the difference of the two fields. -/
@[tex_notation r"@sol@\text{ is a multisoliton as }t\to @l@"]
def IsMultiSolitonAt (sol : H1Solution) (l : Filter ℝ) : Prop :=
  unpack sol as ⟨⟨u, _, _⟩, _, _⟩ in
  ∃ N>0,
    ∃ c a : Fin N → ℝ,
      (∀ i, 0 < c i) ∧ StrictMono c ∧
      Tendsto (fun t => h1Norm
        (SpaceTime.spaceSlice u t - SpaceTime.spaceSlice (solitonSum c a) t))
        l (𝓝 0)

/-- Condition (1.6): uniformly for positive times, arbitrarily little mass
lies sufficiently far to the left of a line moving at some positive speed. -/
@[tex_notation r"@u@\text{ is non-dispersive to the left}"]
def leftTailNonDispersion (u : SpaceTime 1 → ℝ) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧
    ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ),
      ∀ t ≥ (0 : ℝ),
        (∫ x in {x : Space 1 | x 0 < ρ * t - R}, (u ⟨x, t⟩) ^ 2) ≤ ε

/-! ## The target proposition -/

/-- Theorem 1.8: the global KdV solution from a nonzero Schwartz datum,
if non-dispersive for positive times, is a multi-soliton at both time infinities.
The two families are independently quantified; no equality of their phases
or speeds is added to the source conclusion. -/
@[tex_name r"\mathsf{Theorem}_{1.8}"
  names := (sol := r"\operatorname{Sol}")]
def nonDispersiveSchwartzSolutionsAreMultiSolitons
    (u₀ : Space 1 → ℝ) (sol : H1Solution)
    (_schwartz : u₀ ∈ SchwartzFunctions (Space 1) ℝ)
    (_nonzero : u₀ ≠ 0)
    (_initialTrace : ∀ᵐ x ∂volume, sol.u ⟨x, 0⟩ = u₀ x)
    (_nonDispersion : leftTailNonDispersion sol.u) : Prop :=
  IsMultiSolitonAt sol atTop ∧ IsMultiSolitonAt sol atBot

end AnalysisDefsTargets.KdV
