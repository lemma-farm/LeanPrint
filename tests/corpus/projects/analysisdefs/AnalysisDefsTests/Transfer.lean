import AnalysisDefs.Analysis.Sobolev
import Mathlib.Analysis.Distribution.Distribution
import AnalysisDefs.Analysis.SpaceTime
import AnalysisDefs.Analysis.Conservation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Basic

/-!
Independent definition-only clients of the common weak language. These clients
use complex values, non-three-dimensional spatial domains, and rough anisotropic
coefficients. They assert no existence, regularity, or equivalence result.
-/
noncomputable section
set_option autoImplicit false
namespace AnalysisDefsTests.Transfer
open AnalysisDefs AnalysisDefs.Analysis MeasureTheory TopologicalSpace
open scoped Distributions InnerProductSpace ENNReal AnalysisDefs.SpaceTime

/-- A complex-valued weak differential in two real dimensions. The whole
operator-valued derivative is supplied, rather than inferred from a scalar
spatial gradient or a three-dimensional velocity type. -/
structure complexWeakDifferential
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (Du : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) : Prop where
  sobolev : u ∈ W1p Ω 3 ℂ
  differentialMemLp : MemLp Du 3 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))
  weakDerivative : HasWeakDerivativeOn Ω u Du


/-- A genuinely complex-valued distribution equation for a directional
real derivative on a finite-dimensional real carrier with complete complex
values. This uses Mathlib's actual derivative and function embeddings with
separately named local integrability; no real/complex tempered-distribution
conversion occurs. -/
structure complexDistributionDerivative
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2))
    (u g : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop where
  functionLocallyIntegrable : LocallyIntegrableOn u Ω volume
  derivativeLocallyIntegrable : LocallyIntegrableOn g Ω volume
  equation : Distribution.lineDerivCLM v
    (Distribution.ofFun Ω u volume (⊤ : ℕ∞)) =
    Distribution.ofFun Ω g volume (⊤ : ℕ∞)


/-- A screened divergence-form Poisson equation on a bounded open domain in
five dimensions. Coefficients are merely essentially bounded and measurable;
`a` need not be symmetric. The source is L², the screen is nonnegative a.e., and
zero-boundary membership uses the compact-smooth-core convention.

The supplied gradient and flux equation express `-div(a ∇u) + c u = f`.
Ellipticity is a.e.; no pointwise coefficient regularity is smuggled in. -/
structure ScreenedCoefficients (Ω : SpatialDomain 5)
    (a : Space 5 → Space 5 →L[ℝ] Space 5) (c : Space 5 → ℝ) (lam : ℝ) : Prop where
  ellipticityPositive : 0 < lam
  principalBound : MemLp a ⊤ (volume.restrict (Ω : Set (Space 5)))
  reactionBound : MemLp c ⊤ (volume.restrict (Ω : Set (Space 5)))
  reactionNonnegative : ∀ᵐ x ∂volume.restrict (Ω : Set (Space 5)), 0 ≤ c x
  elliptic : ∀ᵐ x ∂volume.restrict (Ω : Set (Space 5)),
    ∀ ξ : Space 5, lam * ‖ξ‖ ^ 2 ≤ ⟪a x ξ, ξ⟫_ℝ

/-- A weak Dirichlet problem composed from coefficients, data, boundary class,
a supplied gradient and the divergence equation. -/
structure roughScreenedPoisson
    (Ω : SpatialDomain 5) (a : Space 5 → Space 5 →L[ℝ] Space 5)
    (c f u : Space 5 → ℝ) (G : Space 5 → Space 5) (lam : ℝ) : Prop where
  boundedDomain : Bornology.IsBounded (Ω : Set (Space 5))
  coefficients : ScreenedCoefficients Ω a c lam
  sourceMemLp : MemLp f 2 (volume.restrict (Ω : Set (Space 5)))
  zeroBoundary : u ∈ W1pZero Ω 2 ℝ
  weakGradient : HasWeakGradientOn Ω u G
  equation : HasWeakDivergenceOn Ω (fun x => -(a x (G x))) (fun x => f x - c x * u x)


/-- Local regularity and the interior continuity equation are named, separate
layers. Independently supplied flux avoids assumptions about products of rough
density and velocity. No initial or boundary trace is inferred. -/
structure weakContinuity
    (Q : SpaceTimeDomain 2) (ρ : SpaceTime 2 → ℝ) (J : SpaceTime 2 → Space 2) : Prop where
  regularity : ConservationRegularityOn Q ρ (fun z => innerSL ℝ (J z)) (fun _ => 0)
  equation : SolvesConservationLawOn Q ρ (fun z => innerSL ℝ (J z)) (fun _ => 0)

/- Space-time is the ordinary product with a named carrier. Standard calculus,
test functions and distributions infer their instances without coordinate adapters. -/
section SpaceTimeInstances
variable {d : ℕ} (Q : SpaceTimeDomain d) (φ : SpaceTime d → ℂ)
#check ContDiff ℝ (⊤ : ℕ∞) φ
#check φ ∈ TestFunctions Q ℂ
#check (𝓓(Q, ℂ))
#check (𝓓'(Q, ℂ))
#check Distribution.ofFun Q φ volume (⊤ : ℕ∞)
#check Distribution.ofFun Q φ volume (⊤ : ℕ∞) =
  Distribution.ofFun Q φ volume (⊤ : ℕ∞)
#synth CompleteSpace (SpaceTime d)
#check (rfl : (volume : Measure (SpaceTime d)) =
  (volume : Measure (Space d × ℝ)))
end SpaceTimeInstances

/- Negative type checks: mismatched spatial dimensions must not be repaired by
implicit identification, and raw-function operators are not distribution operators. -/
#guard_msgs (drop info) in
#check_failure (fun
    (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (Du : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) =>
  HasWeakDerivativeOn Set.univ u Du)

#guard_msgs (drop info) in
#check_failure (fun
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℂ) =>
  (Distribution.lineDerivCLM v : 𝓓'(Ω, ℂ) →L[ℝ] 𝓓'(Ω, ℂ)) u)

#guard_msgs (drop info) in
#check_failure (fun (φ : SpaceTime 2 → ℝ) => Laplacian.laplacian φ)

#guard_msgs (drop info) in
#check_failure (fun (z : SpaceTime 2) => (z : Space 3))

/-- Localization needs only topology, not Euclidean or Hilbert structure. -/
def discreteLocalClass : Set (ℕ → ℝ) :=
  localize Set.univ (fun _ => Set.univ)

/- A singular measure cannot silently define the ordinary Sobolev derivative. -/
#guard_msgs (drop info) in
#check_failure (fun (u : Space 2 → ℝ) (Du : Space 2 → Space 2 →L[ℝ] ℝ) =>
  HasWeakDerivativeOn Set.univ u Du (Measure.dirac (0 : Space 2)))

#check complexWeakDifferential
#check complexDistributionDerivative
#check roughScreenedPoisson
#check weakContinuity

end AnalysisDefsTests.Transfer
