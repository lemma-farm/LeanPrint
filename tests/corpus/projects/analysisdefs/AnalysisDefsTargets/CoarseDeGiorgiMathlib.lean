import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Finiteness
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Calculus.Gradient.Basic
import LeanPrint.Export
import LeanPrint.Presentation

/-!
# Coarse De Giorgi regularity and sharpness (standalone mathematics)

Standalone mathematical version of `AnalysisDefsTargets/CoarseDeGiorgi.lean`.
All mathematical dependencies are in Mathlib; the LeanPrint imports supply only
presentation annotations and mathematical display rules.
The required definitions from `AnalysisDefs.Geometry.Euclidean`,
`AnalysisDefs.Analysis.TestFunctions`, `AnalysisDefs.Analysis.Local`, and
`AnalysisDefsTargets.upstream` are included below. Presentation attributes select the inline declarations
directly, without render commands. All declarations live in a separate namespace so
this module can coexist with the original development.

A comparator for the seventeen challenges in `CoarseDeGiorgiAudit/Challenge`:
https://github.com/scottnarmstrong/CoarseDeGiorgi/tree/main/CoarseDeGiorgiAudit/Challenge
Source snapshot: 200c40c9c55a5e19188739d27466ddffcb2660c4.

Weighted elliptic solutions are taken in the smooth-core space $H^1_a$.
All target propositions are definitions; the contrast helper proves finiteness.
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.L2Operator Topology InnerProductSpace

set_option autoImplicit false
noncomputable section

namespace AnalysisDefsTargets.CoarseDeGiorgiMathlib

-- Shared display conventions, scoped to this standalone document.
attribute [local tex_notation r"\operatorname{tr}(@A@)"] Matrix.trace
attribute [local tex_notation r"@α@\text{ is a measurable space}"] MeasurableSpace
attribute [local tex_notation r"@α@\text{ is finite}"] Fintype
attribute [local tex_notation r"@α@\text{ has decidable equality}"] DecidableEq
attribute [local tex_notation r"\ell^2(@n@;@𝕜@)"] EuclideanSpace

@[tex "Euclidean space and test functions"] section Foundations

/-- The Euclidean spatial domain. -/
@[tex "Euclidean space", tex_notation r"\mathbb R^{@d@}"]
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Smooth compactly supported functions with topological support contained in `Ω`.
The domain need not be open. Ordinary normed-space instances cover both spatial
and space-time domains, with scalar or vector-valued targets. -/
@[tex "Smooth compactly supported tests", tex_notation r"C_c^\infty(@Ω@;@F@)"]
def TestFunctions
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] : Set (E → F) :=
  {φ | ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω}

/-- The predicate holds on every compact subset of a region. Constants or
representatives chosen inside `P` may depend on the compact subset.

This accepts arbitrary sets and arbitrary data. It asserts no neighborhood
condition: equivalence with `LocallyOn` requires hypotheses on both the space
and the predicate. Unlike `localize`, the subsets themselves are compact. -/
@[tex "Properties on compact subsets", tex_notation r"\operatorname{OnCompacts}(@P@,@a@,@Ω@)"]
def OnCompacts {X A : Type*} [TopologicalSpace X]
    (P : A → Set X → Prop) (a : A) (Ω : Set X) : Prop :=
  ∀ K : Set X, IsCompact K → K ⊆ Ω → P a K

end Foundations

local notation "e[" i "]" => EuclideanSpace.single i (1 : ℝ)
local notation "OnCompacts[" Ω "] " P:arg => fun a => OnCompacts P a Ω

@[tex "Reusable geometry"] section Geometry

/-- The open axis-parallel cube $Q(z,\ell)=\{x:|x_i-z_i|<\ell/2\ \forall i\}$.
The parameter $\ell$ is the side length, with its intended range $\ell>0$. -/
@[tex_name "Q" names := (ℓ := r"\ell"), tex_notation r"Q(@z@,@ℓ@)", tex "Open cubes"]
def openCube {d : ℕ} (z : Space d) (ℓ : ℝ) : Set (Space d) :=
  {x | ∀ i, |x i - z i| < ℓ / 2}

/-- The open Kuhn simplex in $Q(z,\ell)$ selected by the coordinate ordering
$y_{\pi(0)}<\cdots<y_{\pi(d-1)}$, where $x=z+\ell y$ and
$|y_i|<1/2$. The intended side length is $\ell>0$. -/
@[tex_name "Delta" names := (ℓ := r"\ell"), tex_notation r"\Delta_{@π@}(@z@,@ℓ@)", tex "Open Kuhn simplices"]
def openKuhnSimplex {d : ℕ} (z : Space d) (ℓ : ℝ)
    (π : Equiv.Perm (Fin d)) : Set (Space d) :=
  {x | ∃ y : Space d, x = z + ℓ • y ∧
    (∀ i, |y i| < 1 / 2) ∧
    (∀ i j : Fin d, i < j → y (π i) < y (π j))}

end Geometry

@[tex "Triadic cubes and simplices"] section TriadicGeometry

/-- The centred integer offset $z_k(j)$ of a triadic index $j$ at level $k$. The corresponding
cells have side length $3^{-k}$. -/
@[tex_name r"z", tex "Centred triadic indices"]
def gridOffset {d : ℕ} (k : ℕ) (j : Fin d → Fin (3 ^ k)) : Fin d → ℤ :=
  fun i => (j i : ℤ) - (((3 ^ k - 1) / 2 : ℕ) : ℤ)

/-- A triadic cube index and a coordinate ordering specify one simplex. Level $k$ contains
$d!\,3^{kd}$ indexed cells of side scale $3^{-k}$. -/
@[tex_notation r"\mathcal I_{@d@,@k@}", tex "Simplex indices"]
abbrev SimplexIndex (d k : ℕ) :=
  (Fin d → Fin (3 ^ k)) × Equiv.Perm (Fin d)

/-- The open Kuhn simplex indexed by $\eta$ at triadic resolution $3^{-k}$. -/
@[tex_notation r"\Delta_{@k@,@η@}", tex "The triadic simplex cells"]
def simplexCell {d : ℕ} (k : ℕ) (η : SimplexIndex d k) : Set (Space d) :=
  let ⟨j, π⟩ := η
  openKuhnSimplex
    (WithLp.toLp 2 (fun i => (3 : ℝ) ^ (-(k : ℤ)) * (gridOffset k j i : ℝ)))
    ((3 : ℝ) ^ (-(k : ℤ))) π

/-- The cube of side $3^{-k}$ centred at $3^{-k}z_k(j)$. At level $k$, these $3^{kd}$ open cubes
tile $Q(0,1)$ up to boundaries. -/
@[tex_notation r"Q_{@k@,@j@}", tex "The triadic cubes"]
def triadicCube {d : ℕ} (k : ℕ) (j : Fin d → Fin (3 ^ k)) : Set (Space d) :=
  {x | x - WithLp.toLp 2 (fun i => (3 : ℝ) ^ (-(k : ℤ)) * (gridOffset k j i : ℝ)) ∈
    openCube 0 ((3 : ℝ) ^ (-(k : ℤ)))}

end TriadicGeometry

@[tex "Quadratic energy and symmetric ellipticity"] section QuadraticForms

/-- The quadratic energy $\mathcal E_A(G;\mu)=\int(G\cdot AG)_+\,d\mu$.
Here $r_+=\max\{r,0\}$. The energy is unnormalized and takes values in $[0,\infty]$. For positive semidefinite
$A$, the positive-part truncation has no effect. -/
@[tex_notation r"\mathcal E_{@A@}(@G@;@μ@)", tex "Quadratic energy"]
def quadraticEnergy {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (A : X → Matrix ι ι ℝ) (G : X → EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (⟪G x, WithLp.toLp 2 ((A x) *ᵥ WithLp.ofLp (G x))⟫_ℝ) ∂μ

/-- Symmetric quadratic-form bounds $\lambda I\preceq A(x)\preceq\Lambda I$
for $\mu$-almost every $x$. Positivity of $\lambda$ is a separate hypothesis. -/
@[tex_notation r"@lam@ I\preceq @A@\preceq @Λ@ I\allowbreak\quad @μ@\text{-a.e.}" (prec := 50), tex "Symmetric ellipticity bounds"]
def HasSymmetricEllipticityBounds {X ι : Type*} [MeasurableSpace X]
    [Fintype ι] (μ : Measure X) (lam Λ : ℝ)
    (A : X → Matrix ι ι ℝ) : Prop :=
  ∀ᵐ x ∂μ, (A x).IsHermitian ∧ ∀ ξ : EuclideanSpace ℝ ι,
    lam * ⟪ξ, ξ⟫_ℝ ≤ ⟪ξ, WithLp.toLp 2 ((A x) *ᵥ WithLp.ofLp ξ)⟫_ℝ ∧
    ⟪ξ, WithLp.toLp 2 ((A x) *ᵥ WithLp.ofLp ξ)⟫_ℝ ≤ Λ * ⟪ξ, ξ⟫_ℝ

/-- The radial isotropic coefficient $x\mapsto a(|x|)I_d$, with scalar profile $a:\mathbb
R\to\mathbb R$. No regularity or positivity of the profile is imposed by this definition. -/
@[tex_notation r"@a@(\lVert @x@\rVert)I_{@d@}", tex "Radial isotropic coefficients"]
def radialField (d : ℕ) (a : ℝ → ℝ) (x : Space d) : Matrix (Fin d) (Fin d) ℝ :=
  a ‖x‖ • (1 : Matrix (Fin d) (Fin d) ℝ)

end QuadraticForms

@[tex "General Sobolev definitions"] section Sobolev

/-- The order-$j$ weak derivative array of $w$ on an open set $U$, indexed by ordered coordinate
tuples. Each entry satisfies integration by parts against smooth compactly supported tests. At
order zero, its unique entry is $w$ almost everywhere. -/
@[tex_notation r"@D@=D^{@j@}@w@\text{ weakly on }@U@", tex "Weak derivative arrays"]
def HasWeakDerivativeArrayOn {d : ℕ} (U : Set (Space d)) (j : ℕ) (w : Space d → ℝ)
    (D : (Fin j → Fin d) → Space d → ℝ) : Prop :=
  IsOpen U ∧ LocallyIntegrableOn w U volume ∧
    ∀ ι : Fin j → Fin d,
      LocallyIntegrableOn (D ι) U volume ∧
        ∀ φ ∈ TestFunctions U ℝ,
          ∫ x in U, w x * iteratedFDeriv ℝ j φ x (fun k => e[ι k]) ∂volume =
            (-1) ^ j * ∫ x in U, D ι x * φ x ∂volume

/-- The Gagliardo seminorm $[f]_{\sigma,r;U}=\left(\int_U\int_U
\frac{\|f(x)-f(y)\|^r}{|x-y|^{d+\sigma r}}\,dx\,dy\right)^{1/r}$. The usual fractional Sobolev
range is $0<\sigma<1$ and $1\le r<\infty$. -/
@[tex_notation r"[@f@]_{@σ@,@r@;@U@}", tex "The Gagliardo seminorm"]
def gagliardoSeminorm {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    (U : Set (Space d)) (σ r : ℝ) (f : Space d → F) : ℝ≥0∞ :=
  (∫⁻ z : Space d × Space d,
      let ⟨x, y⟩ := z
      ENNReal.ofReal (‖f x - f y‖ ^ r / dist x y ^ ((↑d) + σ * r))
    ∂((volume.restrict U).prod (volume.restrict U))).rpow (1 / r)

/-- The Sobolev--Slobodeckij norm of order $s\ge0$ and exponent $1\le\xi<\infty$. Write
$s=m+\sigma$. Combine the $L^\xi$ norms of weak derivative arrays through order $m$ with the
order-$\sigma$ Gagliardo seminorm of the highest array, omitting the latter when $\sigma=0$.
Arrays carry the Euclidean norm with ordered-tuple multiplicities. The infimum is over weak
derivative representatives, unique almost everywhere on open sets. A missing derivative
family, including on a nonopen domain, gives $\infty$. -/
@[tex_notation r"\lVert @w@\rVert_{W^{@s@,@ξ@}(@U@)}", tex "The Sobolev--Slobodeckij norm"]
def sobolevSlobodeckijNorm {d : ℕ} (U : Set (Space d)) (s ξ : ℝ) (w : Space d → ℝ) : ℝ≥0∞ :=
  let m := ⌊s⌋₊
  let σ := s - m
  ⨅ (D : (j : Fin (m + 1)) → (Fin j → Fin d) → Space d → ℝ)
    (_ : ∀ j : Fin (m + 1), HasWeakDerivativeArrayOn U j w (D j)),
    ((∑ j : Fin (m + 1),
        (eLpNorm (fun x => WithLp.toLp 2 (fun ι => D j ι x)) (ENNReal.ofReal ξ)
          (volume.restrict U)).rpow ξ) +
      (if σ = 0 then 0
        else (gagliardoSeminorm U (σ) ξ
          (fun x => WithLp.toLp 2 (fun ι => D (Fin.last m) ι x))).rpow ξ)).rpow
      (1 / ξ)

/-- The scalar-test negative Sobolev size
$\|b\|^{\mathrm{sc}}_{-s,p;U}=\sup_g\|\int_U gb\|$, where bounded scalar tests
satisfy $\|g\|_{W^{s,p'}(U)}\leq1$ and $p'=p/(p-1)$.
Tests use the full Sobolev norm, without a zero-trace condition. For integrable fields this defines a scalar-test size. It does not
assert identification with a dual norm defined using matrix-valued tests. -/
@[tex_notation r"\lVert @b@\rVert^{\mathrm{sc}}_{-@s@,@p@;@U@}", tex "Scalar-test negative Sobolev size"]
def scalarTestNegativeSobolevSize {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (U : Set (Space d)) (b : Space d → F)
    (s p : ℝ) : ℝ≥0∞ :=
  ⨆ (g : Space d → ℝ) (_ : MemLp g ⊤ (volume.restrict U))
    (_ : sobolevSlobodeckijNorm U s (p / (p - 1)) g ≤ 1),
    ‖∫ x in U, g x • b x‖ₑ

end Sobolev

@[tex "Centred cubes"] section

/-- The open cube $\square_\rho=(-\rho/2,\rho/2)^d$, parametrized by side length. -/
@[tex_notation r"\square_{@ρ@}", tex "Centred cubes"]
private abbrev cube {d : ℕ} (ρ : ℝ) : Set (Space d) := openCube 0 ρ

end

@[tex "Coefficient fields and weighted energy"] section Coefficients

/-- A coefficient field is almost-everywhere strongly measurable on $V$, satisfies $a(x)\succ0$
for almost every $x\in V$, and has $\operatorname{tr}a,\operatorname{tr}(a^{-1})\in L^1(V)$. -/
@[tex "Admissible coefficients", tex_notation r"@a@\text{ is admissible on }@V@"]
structure IsAdmissibleCoefficient {d : ℕ} (V : Set (Space d)) (a : Space d → Matrix (Fin d) (Fin d) ℝ) : Prop where
  /-- Almost-everywhere strong measurability on $V$. -/
  measurable : AEStronglyMeasurable a (volume.restrict V)
  /-- Positive definiteness $a(x)\succ0$ for almost every $x\in V$. -/
  positiveDefinite : ∀ᵐ x ∂(volume.restrict V), (a x).PosDef
  /-- Integrability of $\operatorname{tr}a$ on $V$. -/
  traceIntegrable : Integrable (fun x => (a x).trace) (volume.restrict V)
  /-- Integrability of $\operatorname{tr}(a^{-1})$ on $V$. -/
  inverseTraceIntegrable : Integrable (fun x => ((a x)⁻¹).trace) (volume.restrict V)

end Coefficients

@[tex "Weighted Sobolev regularity and solutions"] section WeightedSolutions

/-- The smooth energy core consists of functions smooth on $V$, integrable on $V$, and of finite
weighted energy. No support or boundary condition is imposed. -/
@[tex "The smooth energy core", tex_notation r"@φ@\in\mathcal C_{@a@}(@V@)"]
structure IsWeightedSmoothCore {d : ℕ} (a : Space d → Matrix (Fin d) (Fin d) ℝ)
    (V : Set (Space d)) (φ : Space d → ℝ) : Prop where
  /-- Smoothness on $V$. -/
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ V
  /-- Integrability on $V$. -/
  integrable : Integrable φ (volume.restrict V)
  /-- Finite weighted energy of $\nabla\varphi$. -/
  finiteEnergy : quadraticEnergy (volume.restrict V) a (gradient φ) < ⊤

/-- A smooth-core sequence is Cauchy in squared mean plus weighted energy, converges locally in
$L^1$ to $u$, and has gradients converging to $G$ in weighted energy. The mean is normalized;
the energy is not. -/
@[tex "Approximation in weighted energy", tex_notation r"@φ@\text{ approximates }(@u@,@G@)\text{ in }H^1_{@a@}(@V@)"]
structure IsWeightedSobolevApproximation {d : ℕ} (a : Space d → Matrix (Fin d) (Fin d) ℝ)
    (V : Set (Space d)) (u : Space d → ℝ) (G : Space d → Space d)
    (φ : ℕ → Space d → ℝ) : Prop where
  /-- Every approximant belongs to the smooth energy core. -/
  smoothCore : ∀ n, IsWeightedSmoothCore a V (φ n)
  /-- Cauchy control in the square of the normalized mean plus unnormalized weighted energy. -/
  meanEnergyCauchy : ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      ENNReal.ofReal ((⨍ x in V, φ n x - φ m x) ^ 2) +
        quadraticEnergy (volume.restrict V) a
          (gradient (φ n) - gradient (φ m)) <
        ENNReal.ofReal ε
  /-- Convergence to $u$ in $L^1(K)$ for every compact $K\subseteq V$. -/
  locallyL1Convergent : ∀ K : Set (Space d), IsCompact K → K ⊆ V →
    Tendsto (fun n => ∫⁻ x in K, ‖φ n x - u x‖ₑ) atTop (𝓝 0)
  /-- Convergence of $\nabla\varphi_n$ to $G$ in weighted energy. -/
  gradientEnergyConvergent :
    Tendsto (fun n => quadraticEnergy (volume.restrict V) a (gradient (φ n) - G))
      atTop (𝓝 0)

/-- The weighted smooth-core completion, represented by measurable pairs $(u,G)$.
The chosen gradient $G$ is supplied by approximation; no additional distributional-gradient
condition is imposed. -/
@[tex "The weighted Sobolev space", tex_notation r"H^1_{@a@}(@V@)"]
def weightedSobolevSpace {d : ℕ} (a : Space d → Matrix (Fin d) (Fin d) ℝ)
    (V : Set (Space d)) : Set ((Space d → ℝ) × (Space d → Space d)) :=
  {pair | let ⟨u, G⟩ := pair
    AEStronglyMeasurable u (volume.restrict V) ∧
    AEStronglyMeasurable G (volume.restrict V) ∧
    ∃ φ : ℕ → Space d → ℝ, IsWeightedSobolevApproximation a V u G φ}

/-- Weighted solutions: pairs in $H^1_a(V)$ with integrable flux pairing and
vanishing weak equation for every smooth compactly supported test.
The paper writes $\mathcal C_{\mathrm{sol}}(V)$ with the coefficient field fixed.
Here $\mathcal S_a(V)$ makes that field explicit and retains the representative
pair $(u,G)$ supplied by weighted approximation. On admissible cubes and simplices,
Proposition A.1 identifies $G$ with the weak gradient of $u$. -/
@[tex "Weighted solutions", tex_notation r"\mathcal S_{@a@}(@V@)"]
def weightedSolutions {d : ℕ} (a : Space d → Matrix (Fin d) (Fin d) ℝ)
    (V : Set (Space d)) : Set ((Space d → ℝ) × (Space d → Space d)) :=
  {pair | let ⟨u, G⟩ := pair
    (u, G) ∈ weightedSobolevSpace a V ∧
    ∀ φ ∈ TestFunctions V ℝ,
      Integrable (fun x => ⟪gradient φ x, (a x).toEuclideanLin (G x)⟫_ℝ)
        (volume.restrict V) ∧
      ∫ x in V, ⟪gradient φ x, (a x).toEuclideanLin (G x)⟫_ℝ ∂volume = 0}

/-- Weighted subsolutions: pairs in $H^1_a(V)$ with integrable flux pairing and
nonpositive weak equation for every globally nonnegative smooth compactly supported test.
Integrability is required only for these tests.
The corresponding paper notation is $\mathcal C_{\mathrm{sub}}(V)$; here
$\mathcal S^-_a(V)$ retains the coefficient field and the representative pair
$(u,G)$ explicitly. -/
@[tex "Weighted subsolutions", tex_notation r"\mathcal S^{-}_{@a@}(@V@)"]
def weightedSubsolutions {d : ℕ} (a : Space d → Matrix (Fin d) (Fin d) ℝ)
    (V : Set (Space d)) : Set ((Space d → ℝ) × (Space d → Space d)) :=
  {pair | let ⟨u, G⟩ := pair
    (u, G) ∈ weightedSobolevSpace a V ∧
    ∀ φ ∈ TestFunctions V ℝ, (∀ x, 0 ≤ φ x) →
      Integrable (fun x => ⟪gradient φ x, (a x).toEuclideanLin (G x)⟫_ℝ)
        (volume.restrict V) ∧
      ∫ x in V, ⟪gradient φ x, (a x).toEuclideanLin (G x)⟫_ℝ ∂volume ≤ 0}

/-- A pair is a weighted supersolution when its negative is a weighted subsolution.
The paper expresses this through $-u\in\mathcal C_{\mathrm{sub}}(V)$.
Here $\mathcal S^+_a(V)$ names the corresponding class of representative pairs. -/
@[tex "Weighted supersolutions", tex_notation r"\mathcal S^{+}_{@a@}(@V@)"]
def weightedSupersolutions {d : ℕ} (a : Space d → Matrix (Fin d) (Fin d) ℝ)
    (V : Set (Space d)) : Set ((Space d → ℝ) × (Space d → Space d)) :=
  {pair | let ⟨u, G⟩ := pair
    (-u, -G) ∈ weightedSubsolutions a V}

end WeightedSolutions

-- Short Lean syntax for the displayed set definitions.
local notation "𝒮(" a "," V ")" => weightedSolutions a V
local notation "𝒮⁻(" a "," V ")" => weightedSubsolutions a V
local notation "𝒮⁺(" a "," V ")" => weightedSupersolutions a V

@[tex "Response coefficients and moments"] section Responses

/-- The supremum of the normalized average of $-G\cdot aG+2e\cdot aG$ over weighted solutions
$(u,G)$ on $V$. The response takes values in $[-\infty,\infty]$. -/
@[tex_notation r"\mathcal R^{+}_{@a@}(@V@,@e@)", tex "Upper directional response"]
def upperDirectionalResponse {d : ℕ} (a : Space d → Matrix (Fin d) (Fin d) ℝ)
    (V : Set (Space d)) (e : Space d) : EReal :=
  ⨆ u, ⨆ G, ⨆ (_ : (u, G) ∈ 𝒮(a, V)),
    (((⨍ x in V, -(⟪G x, (a x).toEuclideanLin (G x)⟫_ℝ) +
      2 * (⟪e, (a x).toEuclideanLin (G x)⟫_ℝ)) : ℝ) : EReal)

/-- The supremum of the normalized average of $-G\cdot aG+2e\cdot G$ over weighted solutions
$(u,G)$ on $V$. The response takes values in $[-\infty,\infty]$. -/
@[tex_notation r"\mathcal R^{-}_{@a@}(@V@,@e@)", tex "Lower directional response"]
def lowerDirectionalResponse {d : ℕ} (a : Space d → Matrix (Fin d) (Fin d) ℝ)
    (V : Set (Space d)) (e : Space d) : EReal :=
  ⨆ u, ⨆ G, ⨆ (_ : (u, G) ∈ 𝒮(a, V)),
    (((⨍ x in V, -(⟪G x, (a x).toEuclideanLin (G x)⟫_ℝ) + 2 * (⟪e, G x⟫_ℝ)) : ℝ) : EReal)

/-- The upper response matrix, defined by polarization of the upper directional response after
conversion to real values. We write $\operatorname{toReal}(r)=r$ for finite $r$ and $\operatorname{toReal}(\pm\infty)=0$. Positivity and the
quadratic-form identity on simplex cells are specified by the response target below. -/
@[tex_notation r"\mathbf a_{@a@}(@V@)", tex "The upper response matrix"]
def upperResponse {d : ℕ} (a : Space d → Matrix (Fin d) (Fin d) ℝ)
    (V : Set (Space d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j =>
    ((upperDirectionalResponse a V
        (e[i] + e[j])).toReal -
      (upperDirectionalResponse a V
        (e[i] - e[j])).toReal) / 4

/-- The inverse lower response matrix, defined directly by polarization of the lower directional
response after conversion to real values; no previously defined matrix is inverted. Both
signed infinities convert to zero. Its quadratic-form identity is part of the response target. -/
@[tex_notation r"\mathbf a_{*,@a@}^{-1}(@V@)", tex "The inverse lower response matrix"]
def lowerResponseInv {d : ℕ} (a : Space d → Matrix (Fin d) (Fin d) ℝ)
    (V : Set (Space d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j =>
    ((lowerDirectionalResponse a V
        (e[i] + e[j])).toReal -
      (lowerDirectionalResponse a V
        (e[i] - e[j])).toReal) / 4

/-- The upper response moment $\Lambda_{s,1,p}$ from (3.12). The average at each level is the
arithmetic average over its $d!\,3^{kd}$ indexed Kuhn simplices, and matrix norms are
Euclidean operator norms.
In $\Lambda_{s,1,p}(a)$ the argument $a$ is the coefficient field; the domain is
fixed to our unit cube $\square_1$. The paper instead writes
$\Lambda_{s,1,p}(\square_0)$, displaying the unit domain and suppressing its
coefficient dependence. Its $\square_0$ is our $\square_1$. -/
@[tex_notation r"\Lambda_{@s@,1,@p@}(@a@)", tex "Upper response moment"]
def upperMoment {d : ℕ} (a : Space d → Matrix (Fin d) (Fin d) ℝ)
    (s p : ℝ) : ℝ≥0∞ :=
  ((1 - 3 ^ (-s)) *
    ∑' k : ℕ, 3 ^ (-(↑k) * s) *
      ((∑ η : SimplexIndex d k, ‖upperResponse a (simplexCell k η)‖ₑ ^ p) /
        Fintype.card (SimplexIndex d k)) ^ (1 / (2 * p))) ^ 2

/-- The lower response moment $\lambda_{t,1,q}$ from (3.13), formed from inverse lower responses.
Cell averages are arithmetic averages over indices, and matrix norms are Euclidean operator
norms.
Likewise, our $\lambda_{t,1,q}(a)$ displays the coefficient field, while the
paper's $\lambda_{t,1,q}(\square_0)$ displays the fixed unit domain. -/
@[tex_notation r"\lambda_{@t@,1,@q@}(@a@)", tex "Lower response moment"]
def lowerMoment {d : ℕ} (a : Space d → Matrix (Fin d) (Fin d) ℝ)
    (t q : ℝ) : ℝ≥0∞ :=
  ((1 - 3 ^ (-t)) *
    ∑' k : ℕ, 3 ^ (-(↑k) * t) *
      ((∑ η : SimplexIndex d k, ‖lowerResponseInv a (simplexCell k η)‖ₑ ^ q) /
        Fintype.card (SimplexIndex d k)) ^ (1 / (2 * q))) ^ (-2 : ℝ)

/-- The coarse contrast $\Theta=\Lambda_{s,1,p}/\lambda_{t,1,q}$ from (1.6). -/
@[tex_notation r"\Theta_{@s@,@t@,@p@,@q@}(@a@)", tex "Coarse contrast"]
def contrast {d : ℕ} (a : Space d → Matrix (Fin d) (Fin d) ℝ)
    (s t p q : ℝ) : ℝ≥0∞ :=
  upperMoment a s p / lowerMoment a t q

/-- A finite upper response moment and a positive lower response moment give finite contrast. -/
@[tex "Finiteness of the coarse contrast", aesop (rule_sets := [finiteness]) safe]
theorem contrast_ne_top {d : ℕ} (a : Space d → Matrix (Fin d) (Fin d) ℝ)
    (s t p q : ℝ) (hu : upperMoment a s p < ⊤) (hl : 0 < lowerMoment a t q) :
    contrast a s t p q ≠ ⊤ :=
  ENNReal.div_ne_top (ne_top_of_lt hu) (ne_of_gt hl)

/-- The moment margin $\theta=1-s-t-\frac{d-1}{2}(p^{-1}+q^{-1})$. The regularity targets require
$\theta>0$. -/
@[tex_notation r"\theta_{@d@}(@p@,@q@,@s@,@t@)", tex "The admissible moment margin"]
def momentMargin (d : ℕ) (p q s t : ℝ) : ℝ :=
  1 - s - t - (((↑d) - 1) / 2) * (1 / p + 1 / q)

/-- The critical weak-Harnack exponent $\eta_{\mathrm c}=d/(d-2+2t+d/q)$. -/
@[tex_notation r"\eta_{\mathrm c,@d@}(@q@,@t@)", tex "The critical weak Harnack exponent"]
def criticalExponent (d : ℕ) (q t : ℝ) : ℝ :=
  d / ((↑d) - 2 + 2 * t + d / q)

end Responses

@[tex "Response-moment targets"] section ResponseTargets

/-- The response target: admissible coefficients on $\square_1$ have positive-definite response
matrices on every indexed simplex cell, and their quadratic forms equal the directional
responses. -/
@[tex "Response matrices · Positivity and quadratic forms", tex_notation r"\mathsf{Response}(@d@,@a@)"]
def responseQuadraticForms (d : ℕ) (a : Space d → Matrix (Fin d) (Fin d) ℝ)
    (_ha : IsAdmissibleCoefficient (cube 1) a) : Prop :=
  ∀ k (η : SimplexIndex d k),
    ((upperResponse a (simplexCell k η)).PosDef ∧
      ∀ e : Space d,
        ((⟪e, (upperResponse a (simplexCell k η)).toEuclideanLin e⟫_ℝ : ℝ) : EReal) =
          upperDirectionalResponse a (simplexCell k η) e) ∧
    ((lowerResponseInv a (simplexCell k η)).PosDef ∧
      ∀ e : Space d,
        ((⟪e, (lowerResponseInv a (simplexCell k η)).toEuclideanLin e⟫_ℝ : ℝ) : EReal) =
          lowerDirectionalResponse a (simplexCell k η) e)

/-- Theorem C: for $d\ge3$, $p,q>1$, $s,t>0$ and $\theta>0$, the Harnack constant depends only on
$d,p,q,s,t$. Admissible coefficients with $\Lambda_{s,1,p}<\infty$ and $\lambda_{t,1,q}>0$
obey the displayed estimate for nonnegative weighted solutions. -/
@[tex "Theorem C · Harnack inequality", tex_notation r"\mathsf H_{\mathrm{resp}}(@d@,@p@,@q@,@s@,@t@)"]
def harnack
    (d : ℕ) (_hd : 3 ≤ d) (p q s t : ℝ)
    (_hp : 1 < p) (_hq : 1 < q) (_hs : 0 < s) (_ht : 0 < t)
    (_hθ : 0 < momentMargin d p q s t) : Prop :=
  ∃ C : ℝ≥0,
    ∀ (a : Space d → Matrix (Fin d) (Fin d) ℝ), IsAdmissibleCoefficient (cube 1) a →
      upperMoment a s p < ⊤ →
      0 < lowerMoment a t q →
      ∀ u G, (u, G) ∈ 𝒮(a, cube 1) →
        (∀ᵐ x ∂(volume.restrict (cube 1)), 0 ≤ u x) →
        eLpNorm u ⊤ (volume.restrict (cube (1 / 2))) ≤
          ENNReal.ofReal
            (Real.exp (C * Real.sqrt (contrast a s t p q).toReal)) *
            (essInf (fun x => ENNReal.ofReal (u x))
              (volume.restrict (cube (1 / 2))))

/-- Theorem C: weak Harnack for $0<\eta\le\eta_{\mathrm c}$, including the endpoint. The constant
may depend on $\eta,d,p,q,s,t$, but not on the admissible coefficient or nonnegative weighted
supersolution. The underlined $L^\eta$ norm uses normalized volume: $(|U|^{-1}\int_U|u|^\eta)^{1/\eta}$. -/
@[tex "Theorem C · Weak Harnack inequality", tex_notation r"\mathsf{WH}_{\mathrm{resp}}(@d@,@p@,@q@,@s@,@t@)"]
def weakHarnack
    (d : ℕ) (_hd : 3 ≤ d) (p q s t : ℝ)
    (_hp : 1 < p) (_hq : 1 < q) (_hs : 0 < s) (_ht : 0 < t)
    (_hθ : 0 < momentMargin d p q s t) : Prop :=
  -- exponent: 0 < η ≤ r*/2
  ∀ η ∈ Set.Ioc 0 (criticalExponent d q t),
  ∃ C : ℝ≥0,
    ∀ (a : Space d → Matrix (Fin d) (Fin d) ℝ), IsAdmissibleCoefficient (cube 1) a →
      upperMoment a s p < ⊤ →
      0 < lowerMoment a t q →
      ∀ u G, (u, G) ∈ 𝒮⁺(a, cube 1) →
        (∀ᵐ x ∂(volume.restrict (cube 1)), 0 ≤ u x) →
        eLpNorm u (ENNReal.ofReal η)
          ((volume (cube (d := d) (5 / 8)))⁻¹ • volume.restrict (cube (5 / 8))) ≤
          ENNReal.ofReal
            (Real.exp (C * Real.sqrt (contrast a s t p q).toReal)) *
            (essInf (fun x => ENNReal.ofReal (u x))
              (volume.restrict (cube (1 / 2))))

end ResponseTargets

@[tex "Coefficient Lp and Lq estimates"] section CoefficientEstimates

/-- The coefficient-moment margin $\theta_0=1-\frac{d-1}{2}(p^{-1}+q^{-1})$. -/
@[tex_notation r"\theta_{0,@d@}(@p@,@q@)", tex "The coefficient-moment margin"]
def theta0 (d : ℕ) (p q : ℝ) : ℝ :=
  1 - (((↑d) - 1) / 2) * (1 / p + 1 / q)

/-- Theorems A and D(i), Corollary B: local upper boundedness and $L^\eta$-to-$L^\infty$ control
under coefficient moments, for $0<\eta\le2$. One $\gamma>0$ works for every $\eta$; $C$ may
depend on $\eta$, but neither depends on the coefficient or subsolution. The right-hand norm
is finite for $R<1$. -/
@[tex "Theorem D(i) · Local boundedness under coefficient moments", tex_notation r"\mathsf{LB}_{L^p,L^q}(@d@,@p@,@q@,@κ@)"]
def localBoundednessLpLq
    (d : ℕ) (_hd : 3 ≤ d) (p q : ℝ)
    (_hp : 1 < p) (_hq : 1 < q)
    (_hrange : 1 / p + 1 / q < 2 / ((↑d) - 1))
    (κ : ℝ) (_hκ : ((↑d) - 1) / (4 * theta0 d p q) < κ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧
    ∀ η : ℝ, 0 < η → η ≤ 2 →
    ∃ C : ℝ≥0,
      ∀ (a : Space d → Matrix (Fin d) (Fin d) ℝ), IsAdmissibleCoefficient (cube 1) a →
        eLpNorm (fun x => ‖a x‖) (ENNReal.ofReal p)
          (volume.restrict (cube 1)) < ⊤ →
        eLpNorm (fun x => ‖(a x)⁻¹‖) (ENNReal.ofReal q)
          (volume.restrict (cube 1)) < ⊤ →
        let M : ℝ≥0∞ :=
          eLpNorm (fun x => ‖a x‖) (ENNReal.ofReal p)
            (volume.restrict (cube 1)) *
          eLpNorm (fun x => ‖(a x)⁻¹‖) (ENNReal.ofReal q)
            (volume.restrict (cube 1))
        ∀ u G, (u, G) ∈ 𝒮⁻(a, cube 1) →
          (OnCompacts[cube 1] (fun v K =>
            ∃ M : ℝ, ∀ᵐ x ∂volume.restrict K, v x ≤ M)) u ∧
          ∀ (ρ R : ℝ), 1 / 2 ≤ ρ → ρ < R → R ≤ 1 →
            eLpNorm u⁺ ⊤ (volume.restrict (cube ρ)) ≤
              ↑C * (ENNReal.ofReal (R - ρ)).rpow (-(2 * γ / η)) *
                (1 + M).rpow (2 * κ / η) *
                eLpNorm u⁺ (ENNReal.ofReal η) (volume.restrict (cube R)) ∧
            (R < 1 →
              eLpNorm u⁺ (ENNReal.ofReal η) (volume.restrict (cube R)) < ⊤)

/-- Theorems C and D(i): Harnack under coefficient moments, with constant depending only on
$d,p,q$. The coefficient size is the product of the $L^p$ norm of $\|a\|$ and the $L^q$ norm
of $\|a^{-1}\|$ on $\square_1$. -/
@[tex "Theorem D(i) · Harnack under coefficient moments", tex_notation r"\mathsf H_{L^p,L^q}(@d@,@p@,@q@)"]
def harnackLpLq
    (d : ℕ) (_hd : 3 ≤ d) (p q : ℝ)
    (_hp : 1 < p) (_hq : 1 < q)
    (_hrange : 1 / p + 1 / q < 2 / ((↑d) - 1)) : Prop :=
  ∃ C : ℝ≥0,
    ∀ (a : Space d → Matrix (Fin d) (Fin d) ℝ), IsAdmissibleCoefficient (cube 1) a →
      eLpNorm (fun x => ‖a x‖) (ENNReal.ofReal p)
        (volume.restrict (cube 1)) < ⊤ →
      eLpNorm (fun x => ‖(a x)⁻¹‖) (ENNReal.ofReal q)
        (volume.restrict (cube 1)) < ⊤ →
      let M : ℝ≥0∞ :=
        eLpNorm (fun x => ‖a x‖) (ENNReal.ofReal p)
          (volume.restrict (cube 1)) *
        eLpNorm (fun x => ‖(a x)⁻¹‖) (ENNReal.ofReal q)
          (volume.restrict (cube 1))
      ∀ u G, (u, G) ∈ 𝒮(a, cube 1) →
        (∀ᵐ x ∂(volume.restrict (cube 1)), 0 ≤ u x) →
        eLpNorm u ⊤ (volume.restrict (cube (1 / 2))) ≤
          ENNReal.ofReal (Real.exp (C * Real.sqrt M.toReal)) *
            (essInf (fun x => ENNReal.ofReal (u x))
              (volume.restrict (cube (1 / 2))))

/-- Theorems C and D(i): weak Harnack for $0<\eta<dq/(dq+d-2q)$ under coefficient moments. The
endpoint is excluded, the constant may depend on $\eta$, and the left-hand norm uses
normalized measure. -/
@[tex "Theorem D(i) · Weak Harnack under coefficient moments", tex_notation r"\mathsf{WH}_{L^p,L^q}(@d@,@p@,@q@)"]
def weakHarnackLpLq
    (d : ℕ) (_hd : 3 ≤ d) (p q : ℝ)
    (_hp : 1 < p) (_hq : 1 < q)
    (_hrange : 1 / p + 1 / q < 2 / ((↑d) - 1)) : Prop :=
  -- exponent: 0 < η < dq/(dq + d − 2q), the value of r*/2 at t = 0
  ∀ η : ℝ, 0 < η → η < (↑d) * q / ((↑d) * q + (↑d) - 2 * q) →
  ∃ C : ℝ≥0,
    ∀ (a : Space d → Matrix (Fin d) (Fin d) ℝ), IsAdmissibleCoefficient (cube 1) a →
      eLpNorm (fun x => ‖a x‖) (ENNReal.ofReal p)
        (volume.restrict (cube 1)) < ⊤ →
      eLpNorm (fun x => ‖(a x)⁻¹‖) (ENNReal.ofReal q)
        (volume.restrict (cube 1)) < ⊤ →
      let M : ℝ≥0∞ :=
        eLpNorm (fun x => ‖a x‖) (ENNReal.ofReal p)
          (volume.restrict (cube 1)) *
        eLpNorm (fun x => ‖(a x)⁻¹‖) (ENNReal.ofReal q)
          (volume.restrict (cube 1))
      ∀ u G, (u, G) ∈ 𝒮⁺(a, cube 1) →
        (∀ᵐ x ∂(volume.restrict (cube 1)), 0 ≤ u x) →
        eLpNorm u (ENNReal.ofReal η)
          ((volume (cube (d := d) (5 / 8)))⁻¹ • volume.restrict (cube (5 / 8))) ≤
          ENNReal.ofReal (Real.exp (C * Real.sqrt M.toReal)) *
            (essInf (fun x => ENNReal.ofReal (u x))
              (volume.restrict (cube (1 / 2))))

end CoefficientEstimates

@[tex "Cube quasi-norm estimates"] section BesovEstimates

/-! With Nₐ and Nₐ⁻¹ the two quasi-norms below, Theorem D(ii) gives
Λ ≤ d!(1−3⁻ˢ)² Nₐ, λ⁻¹ ≤ d!(1−3⁻ᵗ)² Nₐ⁻¹ and Θ ≤ (d!)² NₐNₐ⁻¹.
Thus the regularity estimates use their product N in place of Θ. These
comparisons explain the source challenges; they are not asserted here. -/

/-- The paper's cube quasi-norm $\mathring B^{-2s}_{p,1/2}$ from (1.12), with values in
$[0,\infty]$. Average the matrix over each triadic cube before taking its Euclidean operator
norm, then average arithmetically over the $3^{kd}$ cubes at level $k$. There is no
geometric-series normalization prefactor.
The paper denotes this quantity by
$\|b\|_{\mathring{\underline B}^{-2s}_{p,1/2}(\square_0)}$.
Our shorter $\mathring B^{-2s}_{p,1/2}$ notation suppresses the underline and the
fixed unit domain, which is $\square_1$ in our side-length convention. The
arithmetic cube averages in the definition retain the paper's normalization. -/
@[tex_notation r"\lVert @b@\rVert_{\mathring B^{-2@s@}_{@p@,1/2}}", tex "The cube quasi-norm"]
def cubeQuasiNorm {d : ℕ} (b : Space d → Matrix (Fin d) (Fin d) ℝ)
    (s p : ℝ) : ℝ≥0∞ :=
  (∑' k : ℕ, 3 ^ (-(↑k) * s) *
    ((∑ j : Fin d → Fin (3 ^ k), ‖⨍ x in triadicCube k j, b x‖ₑ ^ p) /
      Fintype.card (Fin d → Fin (3 ^ k))) ^ (1 / (2 * p))) ^ 2

/-- Theorems A and D(ii), Corollary B: local upper boundedness and $L^\eta$-to-$L^\infty$ control
under cube quasi-norms for $0<\eta\le2$. The endpoint $\eta=2$ is the original estimate; one
$\gamma>0$ serves the whole interval. The constant may depend on $\eta$, and the right-hand
norm is finite for $R<1$. -/
@[tex "Theorem D(ii) · Local boundedness under cube quasi-norms", tex_notation r"\mathsf{LB}_{B}(@d@,@p@,@q@,@s@,@t@)"]
def localBoundednessBesov
    (d : ℕ) (_hd : 3 ≤ d) (p q s t : ℝ)
    (_hp : 1 < p) (_hq : 1 < q)
    (_hs : 0 < s) (_ht : 0 < t)
    (_hθ : 0 < momentMargin d p q s t) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧
    ∀ η : ℝ, 0 < η → η ≤ 2 →
    ∃ C : ℝ≥0,
      ∀ (a : Space d → Matrix (Fin d) (Fin d) ℝ), IsAdmissibleCoefficient (cube 1) a →
        cubeQuasiNorm a s p < ⊤ →
        cubeQuasiNorm (a⁻¹) t q < ⊤ →
        let N : ℝ≥0∞ :=
          cubeQuasiNorm a s p * cubeQuasiNorm (a⁻¹) t q
        ∀ u G, (u, G) ∈ 𝒮⁻(a, cube 1) →
          (OnCompacts[cube 1] (fun v K =>
            ∃ M : ℝ, ∀ᵐ x ∂volume.restrict K, v x ≤ M)) u ∧
          ∀ (ρ R : ℝ), 1 / 2 ≤ ρ → ρ < R → R ≤ 1 →
            eLpNorm u⁺ ⊤ (volume.restrict (cube ρ)) ≤
              ↑C * (ENNReal.ofReal (R - ρ)).rpow (-(2 * γ / η)) *
                N.rpow (((↑d) - 1) / (2 * η * momentMargin d p q s t)) *
                eLpNorm u⁺ (ENNReal.ofReal η) (volume.restrict (cube R)) ∧
            (R < 1 →
              eLpNorm u⁺ (ENNReal.ofReal η) (volume.restrict (cube R)) < ⊤)

/-- Theorems C and D(ii): Harnack with coefficient size equal to the product of the two cube
quasi-norms. The constant depends only on $d,p,q,s,t$. -/
@[tex "Theorem D(ii) · Harnack under cube quasi-norms", tex_notation r"\mathsf H_B(@d@,@p@,@q@,@s@,@t@)"]
def harnackBesov
    (d : ℕ) (_hd : 3 ≤ d) (p q s t : ℝ)
    (_hp : 1 < p) (_hq : 1 < q)
    (_hs : 0 < s) (_ht : 0 < t)
    (_hθ : 0 < momentMargin d p q s t) : Prop :=
  ∃ C : ℝ≥0,
    ∀ (a : Space d → Matrix (Fin d) (Fin d) ℝ), IsAdmissibleCoefficient (cube 1) a →
      cubeQuasiNorm a s p < ⊤ →
      cubeQuasiNorm (a⁻¹) t q < ⊤ →
      let N : ℝ≥0∞ :=
        cubeQuasiNorm a s p * cubeQuasiNorm (a⁻¹) t q
      ∀ u G, (u, G) ∈ 𝒮(a, cube 1) →
        (∀ᵐ x ∂(volume.restrict (cube 1)), 0 ≤ u x) →
        eLpNorm u ⊤ (volume.restrict (cube (1 / 2))) ≤
          ENNReal.ofReal (Real.exp (C * Real.sqrt N.toReal)) *
            (essInf (fun x => ENNReal.ofReal (u x))
              (volume.restrict (cube (1 / 2))))

/-- Theorems C and D(ii): weak Harnack for $0<\eta\le\eta_{\mathrm c}$ under cube quasi-norms. The
endpoint is included; the inverse-coefficient quasi-norm has order $-2t$. The constant may
depend on $\eta$, and the left-hand norm uses normalized measure. -/
@[tex "Theorem D(ii) · Weak Harnack under cube quasi-norms", tex_notation r"\mathsf{WH}_B(@d@,@p@,@q@,@s@,@t@)"]
def weakHarnackBesov
    (d : ℕ) (_hd : 3 ≤ d) (p q s t : ℝ)
    (_hp : 1 < p) (_hq : 1 < q)
    (_hs : 0 < s) (_ht : 0 < t)
    (_hθ : 0 < momentMargin d p q s t) : Prop :=
  -- exponent: 0 < η ≤ r*/2
  ∀ η ∈ Set.Ioc 0 (criticalExponent d q t),
  ∃ C : ℝ≥0,
    ∀ (a : Space d → Matrix (Fin d) (Fin d) ℝ), IsAdmissibleCoefficient (cube 1) a →
      cubeQuasiNorm a s p < ⊤ →
      cubeQuasiNorm (a⁻¹) t q < ⊤ →
      let N : ℝ≥0∞ :=
        cubeQuasiNorm a s p * cubeQuasiNorm (a⁻¹) t q
      ∀ u G, (u, G) ∈ 𝒮⁺(a, cube 1) →
        (∀ᵐ x ∂(volume.restrict (cube 1)), 0 ≤ u x) →
        eLpNorm u (ENNReal.ofReal η)
          ((volume (cube (d := d) (5 / 8)))⁻¹ • volume.restrict (cube (5 / 8))) ≤
          ENNReal.ofReal (Real.exp (C * Real.sqrt N.toReal)) *
            (essInf (fun x => ENNReal.ofReal (u x))
              (volume.restrict (cube (1 / 2))))

end BesovEstimates

@[tex "Scalar-test negative Sobolev estimates"] section SobolevEstimates

/-! The negative norm is dual to Wˢ,p′ on the open cube, tested on bounded
functions; p′ = p/(p−1). Its full weak-derivative arrays and fractional
seminorm are defined above. Both matrix norms are explicitly
assumed integrable, as in the source's W⁻ˢ,p ∩ L¹ hypotheses. These L¹
conditions also follow from the standing weighted coefficient assumption. -/

/-- The negative-size margin $\theta_{\mathrm S}=1-(\alpha+\beta)/2-\frac{d-1}{2}(p^{-1}+q^{-1})$. -/
@[tex_notation r"\theta^{\mathrm{Sob}}_{@d@}(@p@,@q@,@α@,@β@)", tex "The negative Sobolev margin"]
def sobolevTheta (d : ℕ) (p q α β : ℝ) : ℝ :=
  1 - (α + β) / 2 - (((↑d) - 1) / 2) * (1 / p + 1 / q)

/-- Corollary E, (1.18): $L^2$-to-$L^\infty$ control with coefficient size given by the product of
the scalar-test negative Sobolev sizes. Its exponent is $(d-1)/(2\theta_{\mathrm S})$. The
right-hand norm is finite on strictly interior cubes. This target specifies only the $L^2$
estimate. -/
@[tex "Corollary E · Local boundedness under scalar-test negative Sobolev sizes", tex_notation r"\mathsf{LB}_{W}(@d@,@p@,@q@,@α@,@β@)"]
def localBoundednessSobolev
    (d : ℕ) (_hd : 3 ≤ d) (p q α β : ℝ)
    (_hp : 1 < p) (_hq : 1 < q) (_hα : 0 ≤ α) (_hβ : 0 ≤ β)
    (_hθ : 0 < sobolevTheta d p q α β) : Prop :=
  ∃ C : ℝ≥0, ∃ γ : ℝ, 0 < γ ∧
    ∀
      -- coefficient field: `a ∈ W^{−α,p} ∩ L¹` and `a⁻¹ ∈ W^{−β,q} ∩ L¹`
      (a : Space d → Matrix (Fin d) (Fin d) ℝ), IsAdmissibleCoefficient (cube 1) a →
      Integrable (fun x => ‖a x‖) (volume.restrict (cube 1)) →
      Integrable (fun x => ‖(a x)⁻¹‖) (volume.restrict (cube 1)) →
      scalarTestNegativeSobolevSize (cube 1) a α p < ⊤ →
      scalarTestNegativeSobolevSize (cube 1) (a⁻¹) β q < ⊤ →
      let N : ℝ≥0∞ :=
        scalarTestNegativeSobolevSize (cube 1) a α p *
          scalarTestNegativeSobolevSize (cube 1) (a⁻¹) β q
      ∀ u G, (u, G) ∈ 𝒮⁻(a, cube 1) →
        ∀ (ρ₁ ρ₂ : ℝ), 1 / 2 ≤ ρ₁ → ρ₁ < ρ₂ → ρ₂ ≤ 1 →
          eLpNorm u⁺ ⊤ (volume.restrict (cube ρ₁)) ≤
            ↑C * (ENNReal.ofReal (ρ₂ - ρ₁)).rpow (-γ) *
              N.rpow (((↑d) - 1) / (2 * sobolevTheta d p q α β)) *
              eLpNorm u⁺ 2 (volume.restrict (cube ρ₂)) ∧
            (ρ₂ < 1 →
              eLpNorm u⁺ 2 (volume.restrict (cube ρ₂)) < ⊤)

/-- Corollary E, (1.19): Harnack under scalar-test negative Sobolev sizes. The coefficient and its
inverse also have integrable operator norms. Zero orders $\alpha=0$ or $\beta=0$ are allowed. -/
@[tex "Corollary E · Harnack under scalar-test negative Sobolev sizes", tex_notation r"\mathsf H_W(@d@,@p@,@q@,@α@,@β@)"]
def harnackSobolev
    (d : ℕ) (_hd : 3 ≤ d) (p q α β : ℝ)
    (_hp : 1 < p) (_hq : 1 < q) (_hα : 0 ≤ α) (_hβ : 0 ≤ β)
    (_hθ : 0 < sobolevTheta d p q α β) : Prop :=
  ∃ C : ℝ≥0,
    ∀
      -- coefficient field: `a ∈ W^{−α,p} ∩ L¹` and `a⁻¹ ∈ W^{−β,q} ∩ L¹`
      (a : Space d → Matrix (Fin d) (Fin d) ℝ), IsAdmissibleCoefficient (cube 1) a →
      Integrable (fun x => ‖a x‖) (volume.restrict (cube 1)) →
      Integrable (fun x => ‖(a x)⁻¹‖) (volume.restrict (cube 1)) →
      scalarTestNegativeSobolevSize (cube 1) a α p < ⊤ →
      scalarTestNegativeSobolevSize (cube 1) (a⁻¹) β q < ⊤ →
      let N : ℝ≥0∞ :=
        scalarTestNegativeSobolevSize (cube 1) a α p *
          scalarTestNegativeSobolevSize (cube 1) (a⁻¹) β q
      ∀ u G, (u, G) ∈ 𝒮(a, cube 1) →
        (∀ᵐ x ∂(volume.restrict (cube 1)), 0 ≤ u x) →
        eLpNorm u ⊤ (volume.restrict (cube (1 / 2))) ≤
          ENNReal.ofReal (Real.exp (C * Real.sqrt N.toReal)) *
            (essInf (fun x => ENNReal.ofReal (u x))
              (volume.restrict (cube (1 / 2))))

end SobolevEstimates

@[tex "Uniform ellipticity estimates"] section UniformEstimates

/-- Theorem D(i), uniform specialization: local upper boundedness and $L^2$-to-$L^\infty$ control
with coefficient factor $(1+\Lambda/\lambda)^\kappa$. The constants depend only on $d,\kappa$
and precede the ellipticity constants. The right-hand norm is finite for $R<1$. -/
@[tex "Uniform ellipticity · Local boundedness", tex_notation r"\mathsf{LB}_{\mathrm{ell}}(@d@,@κ@)"]
def localBoundednessUniform
    (d : ℕ) (_hd : 3 ≤ d)
    -- coefficient-growth exponent
    (κ : ℝ) (_hκ : ((↑d) - 1) / 4 < κ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧
    ∃ C : ℝ≥0,
      ∀ (lam Λ : ℝ), 0 < lam → lam ≤ Λ →
        ∀ (a : Space d → Matrix (Fin d) (Fin d) ℝ),
          AEStronglyMeasurable a (volume.restrict (cube 1)) →
          HasSymmetricEllipticityBounds (volume.restrict (cube 1)) lam Λ a →
          ∀ u G, (u, G) ∈ 𝒮⁻(a, cube 1) →
            (OnCompacts[cube 1] (fun v K =>
              ∃ M : ℝ, ∀ᵐ x ∂volume.restrict K, v x ≤ M)) u ∧
            ∀ (ρ R : ℝ), 1 / 2 ≤ ρ → ρ < R → R ≤ 1 →
              eLpNorm u⁺ ⊤ (volume.restrict (cube ρ)) ≤
                ↑C * (ENNReal.ofReal (R - ρ)).rpow (-γ) *
                  (ENNReal.ofReal (1 + Λ / lam)).rpow κ *
                  eLpNorm u⁺ 2 (volume.restrict (cube R)) ∧
                (R < 1 →
                  eLpNorm u⁺ 2
                    (volume.restrict (cube R)) < ⊤)

/-- Theorems C and D(i), uniform specialization: Harnack for measurable symmetric uniformly
elliptic coefficients. The constant depends only on $d$, not on $\lambda,\Lambda$, the
coefficient, or the solution. -/
@[tex "Uniform ellipticity · Harnack", tex_notation r"\mathsf H_{\mathrm{ell}}(@d@)"]
def harnackUniform
    (d : ℕ) (_hd : 3 ≤ d) : Prop :=
  ∃ C : ℝ≥0,
    ∀ (lam Λ : ℝ), 0 < lam → lam ≤ Λ →
      ∀ (a : Space d → Matrix (Fin d) (Fin d) ℝ),
        AEStronglyMeasurable a (volume.restrict (cube 1)) →
        HasSymmetricEllipticityBounds (volume.restrict (cube 1)) lam Λ a →
        ∀ u G, (u, G) ∈ 𝒮(a, cube 1) →
          (∀ᵐ x ∂(volume.restrict (cube 1)), 0 ≤ u x) →
          eLpNorm u ⊤ (volume.restrict (cube (1 / 2))) ≤
            ENNReal.ofReal (Real.exp (C * Real.sqrt (Λ / lam))) *
              (essInf (fun x => ENNReal.ofReal (u x))
              (volume.restrict (cube (1 / 2))))

/-- Theorems C and D(i), uniform specialization: weak Harnack for $0<\eta<d/(d-2)$. The endpoint
is excluded. The constant depends only on $d,\eta$; the left-hand norm uses normalized
measure. -/
@[tex "Uniform ellipticity · Weak Harnack", tex_notation r"\mathsf{WH}_{\mathrm{ell}}(@d@)"]
def weakHarnackUniform
    (d : ℕ) (_hd : 3 ≤ d) : Prop :=
  -- exponent: 0 < η < d/(d − 2)
  ∀ η : ℝ, 0 < η → η < (↑d) / ((↑d) - 2) →
  ∃ C : ℝ≥0,
    ∀ (lam Λ : ℝ), 0 < lam → lam ≤ Λ →
      ∀ (a : Space d → Matrix (Fin d) (Fin d) ℝ),
        AEStronglyMeasurable a (volume.restrict (cube 1)) →
        HasSymmetricEllipticityBounds (volume.restrict (cube 1)) lam Λ a →
      ∀ u G, (u, G) ∈ 𝒮⁺(a, cube 1) →
        (∀ᵐ x ∂(volume.restrict (cube 1)), 0 ≤ u x) →
        eLpNorm u (ENNReal.ofReal η)
          ((volume (cube (d := d) (5 / 8)))⁻¹ • volume.restrict (cube (5 / 8))) ≤
          ENNReal.ofReal (Real.exp (C * Real.sqrt (Λ / lam))) *
            (essInf (fun x => ENNReal.ofReal (u x))
              (volume.restrict (cube (1 / 2))))

end UniformEstimates

@[tex "Sharpness of the range and exponents"] section Sharpness

/-- Theorem F: when $\theta_{\mathrm S}\le0$, a measurable everywhere-positive scalar coefficient
independent of the first coordinate admits a weighted solution unbounded near every interior
point of that axis. The prescribed coefficient sizes are finite, and the solution has a finite
positive essential infimum on $\square_{1/2}$. -/
@[tex "Theorem F · Sharpness of the range", tex_notation r"\mathsf F(@d@,@ξ@,@ζ@,@α@,@β@)"]
def sharpness
    (d : ℕ) (_hd : 3 ≤ d) (ξ ζ α β : ℝ)
    (_hξ : 1 < ξ) (_hζ : 1 < ζ) (_hα : 0 ≤ α) (_hβ : 0 ≤ β)
    (_hθ : sobolevTheta d ξ ζ α β ≤ 0) : Prop :=
    ∃ a : Space d → ℝ,
      Measurable a ∧ (∀ x, 0 < a x) ∧
      -- `a` does not depend on the first coordinate
      (∀ x x' : Space d, (∀ i : Fin d, (i : ℕ) ≠ 0 → x i = x' i) → a x = a x') ∧
      IsAdmissibleCoefficient (cube 1) (fun x => a x • (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
      (0 < α → cubeQuasiNorm (fun x => a x • (1 : Matrix (Fin d) (Fin d) ℝ)) (α / 2) ξ < ⊤) ∧
      (α = 0 →
        eLpNorm (fun x => ‖a x • (1 : Matrix (Fin d) (Fin d) ℝ)‖) (ENNReal.ofReal ξ)
          (volume.restrict (cube 1)) < ⊤) ∧
      (0 < β → cubeQuasiNorm (fun x => (a x • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹) (β / 2) ζ < ⊤) ∧
      (β = 0 →
        eLpNorm (fun x => ‖(a x • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹‖) (ENNReal.ofReal ζ)
          (volume.restrict (cube 1)) < ⊤) ∧
      ∃ u G, (u, G) ∈ 𝒮((fun x => a x • (1 : Matrix (Fin d) (Fin d) ℝ)), cube 1) ∧
        (∀ᵐ x ∂(volume.restrict (cube 1)), 1 ≤ u x) ∧
        eLpNorm u ⊤ (volume.restrict (cube (1 / 2))) = ⊤ ∧
        0 < (essInf (fun x => ENNReal.ofReal (u x))
              (volume.restrict (cube (1 / 2)))) ∧
        (essInf (fun x => ENNReal.ofReal (u x))
              (volume.restrict (cube (1 / 2)))) < ⊤ ∧
        -- essentially unbounded near every point `(x₁, 0)` of the axis, `|x₁| < 1/2`
        ∀ x ∈ cube (d := d) 1,
          (∀ i : Fin d, (i : ℕ) ≠ 0 → x i = 0) →
          ∀ N ∈ 𝓝 x, eLpNorm u ⊤ (volume.restrict (N ∩ cube 1)) = ⊤

/-! The sharpness families below consist of solution pairs for every real $\varepsilon$.
Only $0<\varepsilon<1/8$ matters for the estimates and limits. A family given only on
that interval can be extended using an admissible coefficient and the zero
solution elsewhere; coefficient admissibility is required for every real parameter. -/

/-- The family exhibiting optimal polynomial dependence in Proposition 11.2. Coefficients are
admissible for every real $\varepsilon$; bounds concern $0<\varepsilon<1/8$. Each field
specifies the permitted dependence of its constants. -/
@[tex "The polynomial sharpness family",
  tex_notation r"(@a@,@u@,@G@)\text{ is a polynomial sharpness family for }(@p@,@q@,@s@,@t@)"]
structure PolynomialSharpnessFamily {d : ℕ} (p q s t : ℝ)
    (a : ℝ → Space d → Matrix (Fin d) (Fin d) ℝ)
    (u : ℝ → Space d → ℝ) (G : ℝ → Space d → Space d) : Prop where
  /-- Each pair $(u_\varepsilon,G_\varepsilon)$ is a weighted solution for $a_\varepsilon$,
  for every real $\varepsilon$. -/
  solutions : ∀ ε, (u ε, G ε) ∈ 𝒮(a ε, cube 1)
  /-- Admissibility for every $\varepsilon\in\mathbb R$, including outside $(0,1/8)$. -/
  weightedCoefficients : ∀ ε, IsAdmissibleCoefficient (cube 1) (a ε)
  /-- For $0<\varepsilon<1/8$, symmetric ellipticity with a positive lower bound; the ellipticity
  constants may depend on $\varepsilon$. -/
  uniformEllipticity : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 8),
    ∃ lam Λ : ℝ, 0 < lam ∧ HasSymmetricEllipticityBounds (volume.restrict (cube 1)) lam Λ (a ε)
  /-- For $0<\varepsilon<1/8$, the positive part $(u_\varepsilon)_+$ is a weighted subsolution
  with a chosen gradient of its own. -/
  positivePartSubsolution : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 8),
    ∃ G : Space d → Space d,
      ((u ε)⁺, G) ∈ 𝒮⁻(a ε, cube 1)
  /-- One constant bounds the trace and inverse-trace integral for all $0<\varepsilon<1/8$. -/
  traceBound : ∃ C : ℝ, ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 8),
      ∫ x in cube 1, ((a ε x).trace + ((a ε x)⁻¹).trace) ≤ C
  /-- One $C\ge1$ bounds the upper moment and contrast above and below at scale
  $\varepsilon^{-2\theta}$, and the lower moment at scale one, for all $0<\varepsilon<1/8$. -/
  momentBounds : ∃ C : ℝ, 1 ≤ C ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 8),
      ENNReal.ofReal (C⁻¹ * ε ^ (-(2 * momentMargin d p q s t))) ≤
          upperMoment (a ε) s p ∧
        upperMoment (a ε) s p ≤
          ENNReal.ofReal (C * ε ^ (-(2 * momentMargin d p q s t))) ∧
        ENNReal.ofReal C⁻¹ ≤ lowerMoment (a ε) t q ∧
        lowerMoment (a ε) t q ≤ ENNReal.ofReal C ∧
        ENNReal.ofReal (C⁻¹ * ε ^ (-(2 * momentMargin d p q s t))) ≤
          contrast (a ε) s t p q ∧
        contrast (a ε) s t p q ≤
          ENNReal.ofReal (C * ε ^ (-(2 * momentMargin d p q s t)))
  /-- For $0<\varepsilon<1/8$ and $1/2\le\rho<1$, the positive part has essential supremum
  $1+\rho^2/4$ on $\square_\rho$. -/
  positivePartHeight : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 8), ∀ ρ ∈ Set.Ico (1 / 2 : ℝ) 1,
      eLpNorm (u ε)⁺ ⊤ (volume.restrict (cube ρ)) =
        ENNReal.ofReal (1 + ρ ^ 2 / 4)
  /-- For every $\eta>0$, the $L^\eta$ norm is comparable to $\varepsilon^{(d-1)/\eta}$, uniformly
  for $0<\varepsilon<1/8$ and $1/2<R\le1$. -/
  positivePartLpBounds : ∀ η ∈ Set.Ioi (0 : ℝ), ∃ C : ℝ, 1 ≤ C ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 8), ∀ R ∈ Set.Ioc (1 / 2 : ℝ) 1,
        ENNReal.ofReal (C⁻¹ * ε ^ (((↑d) - 1) / η)) ≤
          eLpNorm (u ε)⁺ (ENNReal.ofReal η)
            (volume.restrict (cube R)) ∧
        eLpNorm (u ε)⁺ (ENNReal.ofReal η)
            (volume.restrict (cube R)) ≤
          ENNReal.ofReal (C * ε ^ (((↑d) - 1) / η))
  /-- For $1/2\le\rho<R\le1$, $0<\eta\le2$, and $\nu<(d-1)/(2\eta\theta)$, the displayed ratio
  diverges as $\varepsilon\downarrow0$. -/
  subcriticalPowerDivergence : ∀ ρ R η ν : ℝ, 1 / 2 ≤ ρ → ρ < R → R ≤ 1 → 0 < η → η ≤ 2 →
      ν < ((↑d) - 1) / (2 * η * momentMargin d p q s t) →
      Tendsto
        (fun ε =>
          eLpNorm (u ε)⁺ ⊤ (volume.restrict (cube ρ)) /
            ((contrast (a ε) s t p q).rpow ν *
              eLpNorm (u ε)⁺ (ENNReal.ofReal η)
                (volume.restrict (cube R))))
        (𝓝[>] 0) (𝓝 ⊤)

/-- Proposition 11.2: positive moment margin admits a family saturating the polynomial estimate,
so every smaller contrast exponent fails. -/
@[tex "Proposition 11.2 · Sharpness of the polynomial bound", tex_notation r"\mathsf P_{11.2}(@d@,@p@,@q@,@s@,@t@)"]
def sharpnessPolynomial
    (d : ℕ) (_hd : 3 ≤ d) (p q s t : ℝ)
    (_hp : 1 < p) (_hq : 1 < q) (_hs : 0 < s) (_ht : 0 < t)
    (_hθ : 0 < momentMargin d p q s t) : Prop :=
  ∃ (a : ℝ → Space d → Matrix (Fin d) (Fin d) ℝ)
    (u : ℝ → Space d → ℝ) (G : ℝ → Space d → Space d),
    PolynomialSharpnessFamily p q s t a u G

/-- Proposition 11.3: one radial coefficient and one supersolution family show failure for every
$\eta>\eta_{\mathrm c}$. On $0<\varepsilon<1/8$ the solutions are nonnegative and have a
common positive essential infimum; finiteness of that infimum is not a separate hypothesis.
The normalized weak-Harnack ratio tends to infinity as $\varepsilon\downarrow0$. The target
asserts existence without prescribing a radial-profile formula. -/
@[tex "Proposition 11.3 · Sharpness of the weak Harnack exponent", tex_notation r"\mathsf P_{11.3}(@d@,@p@,@q@,@s@,@t@)"]
def sharpnessWeakHarnack
    (d : ℕ) (_hd : 3 ≤ d) (p q s t : ℝ)
    (_hp : 1 < p) (_hq : 1 < q) (_hs : 0 < s) (_ht : 0 < t)
    (_hθ : 0 < momentMargin d p q s t) : Prop :=
    ∃ a : ℝ → ℝ,
      let A := fun x : Space d => radialField d a x
      -- the radial field: tr a, tr a⁻¹ ∈ L¹, Λ_{s,1,p} < ∞ and λ_{t,1,q} > 0
      IsAdmissibleCoefficient (cube 1) A ∧
      upperMoment A s p < ⊤ ∧
      0 < lowerMoment A t q ∧
      ∃ (u : ℝ → Space d → ℝ) (G : ℝ → Space d → Space d),
        (∀ ε, (u ε, G ε) ∈ 𝒮⁺(A, cube 1)) ∧
        -- nonnegative weighted supersolutions for 0 < ε < 1/8
        (∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 8),
          ∀ᵐ x ∂(volume.restrict (cube 1)), 0 ≤ u ε x) ∧
        -- essinf_{cube(1/2)} u_ε is positive and does not depend on ε
        (∃ m : ℝ≥0∞, 0 < m ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 8),
          (essInf (fun x => ENNReal.ofReal (u ε x))
              (volume.restrict (cube (1 / 2)))) = m) ∧
        -- (11.19): for every η > η_c = r*/2 the weak Harnack ratio tends to ∞
        ∀ η ∈ Set.Ioi (criticalExponent d q t),
          Tendsto (fun ε : ℝ =>
            eLpNorm (u ε) (ENNReal.ofReal η)
              ((volume (cube (d := d) (5 / 8)))⁻¹ • volume.restrict (cube (5 / 8))) /
              (essInf (fun x => ENNReal.ofReal (u ε x))
              (volume.restrict (cube (1 / 2)))))
            (𝓝[>] 0) (𝓝 ⊤)

end Sharpness

end AnalysisDefsTargets.CoarseDeGiorgiMathlib

-- Expand the copied localization predicate into its compact-set quantifiers.
-- This mirrors the shared AnalysisDefs presentation rule for the standalone copy.
initialize LeanPrint.structuralExpansion.set (some fun e => do
  let e := e.headBeta
  unless e.getAppFn.isConstOf ``AnalysisDefsTargets.CoarseDeGiorgiMathlib.OnCompacts do
    return none
  let some body ← Lean.Meta.unfoldDefinition? e (ignoreTransparency := true) | return none
  return some (← Lean.Core.betaReduce body))

