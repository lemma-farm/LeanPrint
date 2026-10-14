import AnalysisDefs.Analysis.TestFunctions
import AnalysisDefs.Analysis.Differential
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Instances.EReal.Lemmas
import LeanPrint.Export

/-!
# Reusable geometry and analytic definitions

Open cubes, Kuhn simplices and their triadic subdivisions, quadratic energies and symmetric ellipticity
bounds, radial isotropic fields, Sobolev--Slobodeckij norms, and scalar-test negative sizes.
Importing this module supplies notation but does not add entries to a document;
use `#render` at the desired location in the importing paper.
The definitions use the library's Euclidean space and test functions.
Matrix notation is attached to Mathlib's existing predicates.
-/

open MeasureTheory Set Filter
open AnalysisDefs AnalysisDefs.Analysis
open scoped AnalysisDefs.Analysis
open scoped BigOperators ENNReal Topology InnerProductSpace Matrix

set_option autoImplicit false
noncomputable section

namespace AnalysisDefs.Geometry

section Geometry

/-- The open axis-parallel cube $Q(z,\ell)=\{x:|x_i-z_i|<\ell/2\ \forall i\}$.
The parameter $\ell$ is the side length, with its intended range $\ell>0$. -/
@[tex_name "Q" names := (ℓ := r"\ell"), tex_notation r"Q(@z@,@ℓ@)"]
def openCube {d : ℕ} (z : Space d) (ℓ : ℝ) : Set (Space d) :=
  {x | ∀ i, |x i - z i| < ℓ / 2}

/-- The open Kuhn simplex in $Q(z,\ell)$ selected by the coordinate ordering
$y_{\pi(0)}<\cdots<y_{\pi(d-1)}$, where $x=z+\ell y$ and
$|y_i|<1/2$. The intended side length is $\ell>0$. -/
@[tex_name "Delta" names := (ℓ := r"\ell"), tex_notation r"\Delta_{@π@}(@z@,@ℓ@)"]
def openKuhnSimplex {d : ℕ} (z : Space d) (ℓ : ℝ)
    (π : Equiv.Perm (Fin d)) : Set (Space d) :=
  {x | ∃ y : Space d, x = z + ℓ • y ∧
    (∀ i, |y i| < 1 / 2) ∧
    (∀ i j : Fin d, i < j → y (π i) < y (π j))}

end Geometry

section TriadicGeometry

/-- The centred integer offset $z_k(j)$ of a triadic index $j$ at level $k$. The corresponding
cells have side length $3^{-k}$. -/
@[tex_name r"z"]
def gridOffset {d : ℕ} (k : ℕ) (j : Fin d → Fin (3 ^ k)) : Fin d → ℤ :=
  fun i => (j i : ℤ) - (((3 ^ k - 1) / 2 : ℕ) : ℤ)

/-- A triadic cube index and a coordinate ordering specify one simplex. Level $k$ contains
$d!\,3^{kd}$ indexed cells of side scale $3^{-k}$. -/
@[tex_notation r"\mathcal I_{@d@,@k@}"]
abbrev SimplexIndex (d k : ℕ) :=
  (Fin d → Fin (3 ^ k)) × Equiv.Perm (Fin d)

/-- The open Kuhn simplex indexed by $\eta$ at triadic resolution $3^{-k}$. -/
@[tex_notation r"\Delta_{@k@,@η@}"]
def simplexCell {d : ℕ} (k : ℕ) (η : SimplexIndex d k) : Set (Space d) :=
  let ⟨j, π⟩ := η
  openKuhnSimplex
    (WithLp.toLp 2 (fun i => (3 : ℝ) ^ (-(k : ℤ)) * (gridOffset k j i : ℝ)))
    ((3 : ℝ) ^ (-(k : ℤ))) π

/-- The cube of side $3^{-k}$ centred at $3^{-k}z_k(j)$. At level $k$, these $3^{kd}$ open cubes
tile $Q(0,1)$ up to boundaries. -/
@[tex_notation r"Q_{@k@,@j@}"]
def triadicCube {d : ℕ} (k : ℕ) (j : Fin d → Fin (3 ^ k)) : Set (Space d) :=
  {x | x - WithLp.toLp 2 (fun i => (3 : ℝ) ^ (-(k : ℤ)) * (gridOffset k j i : ℝ)) ∈
    openCube 0 ((3 : ℝ) ^ (-(k : ℤ)))}

end TriadicGeometry

end AnalysisDefs.Geometry

namespace AnalysisDefs.Analysis

-- These scoped annotations can be reused by any importing comparator.
@[renders_as r"#1\succ0"]
scoped notation "positiveDefinite(" M ")" => Matrix.PosDef M
@[renders_as r"#1\succeq0"]
scoped notation "positiveSemidefinite(" M ")" => Matrix.PosSemidef M
@[renders_as r"#1^{*}=#1"]
scoped notation "hermitian(" M ")" => Matrix.IsHermitian M
attribute [scoped tex_notation r"\operatorname{tr}(@A@)"] Matrix.trace

section QuadraticForms

attribute [scoped tex_notation r"@α@\text{ is a measurable space}"] MeasurableSpace
attribute [scoped tex_notation r"@α@\text{ is finite}"] Fintype
attribute [scoped tex_notation r"@α@\text{ has decidable equality}"] DecidableEq

-- Compact, mathematically explicit notation for extended-real conventions.
attribute [scoped tex_notation r"\ell^2(@n@;@𝕜@)"] EuclideanSpace
-- Positive-part grouping is supplied by the shared expression printer.
scoped notation "extendedNonnegative(" r ")" => ENNReal.ofReal r
scoped notation "finiteNonnegativeValue(" r ")" => ENNReal.toReal r
scoped notation "finiteValue(" x ")" => EReal.toReal x
-- These two expressions are nonnegative for every real argument.
@[renders_as r"\exp(#1)" (priority := 2000)]
scoped notation "ennExp(" x ")" => ENNReal.ofReal (Real.exp x)
@[renders_as r"(#1)^2" (priority := 2000)]
scoped notation "ennSquare(" x ")" => ENNReal.ofReal ((x : ℝ) ^ (2 : ℕ))

@[renders_as r"\lVert #1\rVert"]
scoped notation "extendedNorm(" x ")" => ‖x‖ₑ

/-- Underlined $L^p$ denotes the norm for normalized restricted volume.
For $0<|U|<\infty$ and $0<p<\infty$, it is
$(|U|^{-1}\int_U|f|^p)^{1/p}$. -/
@[renders_as r"\lVert #1\rVert_{\underline L^{#2}(#3)}"]
scoped notation "normalizedLp(" f "," p "," U ")" =>
  eLpNorm f p ((volume U)⁻¹ • volume.restrict U)

/-- The quadratic energy $\mathcal E_A(G;\mu)=\int(G\cdot AG)_+\,d\mu$.
Here $r_+=\max\{r,0\}$. The energy is unnormalized and takes values in $[0,\infty]$. For positive semidefinite
$A$, the positive-part truncation has no effect. -/
@[tex_notation r"\mathcal E_{@A@}(@G@;@μ@)"]
def quadraticEnergy {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (A : X → Matrix ι ι ℝ) (G : X → EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (⟪G x, WithLp.toLp 2 ((A x) *ᵥ WithLp.ofLp (G x))⟫_ℝ) ∂μ

/-- Symmetric quadratic-form bounds $\lambda I\preceq A(x)\preceq\Lambda I$
for $\mu$-almost every $x$. Positivity of $\lambda$ is a separate hypothesis. -/
@[tex_notation r"@lam@ I\preceq @A@\preceq @Λ@ I\allowbreak\quad @μ@\text{-a.e.}" (prec := 50)]
def HasSymmetricEllipticityBounds {X ι : Type*} [MeasurableSpace X]
    [Fintype ι] (μ : Measure X) (lam Λ : ℝ)
    (A : X → Matrix ι ι ℝ) : Prop :=
  ∀ᵐ x ∂μ, (A x).IsHermitian ∧ ∀ ξ : EuclideanSpace ℝ ι,
    lam * ⟪ξ, ξ⟫_ℝ ≤ ⟪ξ, WithLp.toLp 2 ((A x) *ᵥ WithLp.ofLp ξ)⟫_ℝ ∧
    ⟪ξ, WithLp.toLp 2 ((A x) *ᵥ WithLp.ofLp ξ)⟫_ℝ ≤ Λ * ⟪ξ, ξ⟫_ℝ

/-- The radial isotropic coefficient $x\mapsto a(|x|)I_d$, with scalar profile $a:\mathbb
R\to\mathbb R$. No regularity or positivity of the profile is imposed by this definition. -/
@[tex_notation r"@a@(\lVert @x@\rVert)I_{@d@}"]
def radialField (d : ℕ) (a : ℝ → ℝ) (x : Space d) : Matrix (Fin d) (Fin d) ℝ :=
  a ‖x‖ • (1 : Matrix (Fin d) (Fin d) ℝ)

end QuadraticForms

section Sobolev

/-! ## Weak derivatives and fractional Sobolev norms -/

-- Coordinate descriptions of covariant tensor fields and their finite families.
@[renders_as r"\mathcal T^{#1}(\mathbb R^{#2})"]
scoped notation "tensorFields(" j "," d ")" => (Fin j → Fin d) → Space d → ℝ
-- Lean lacks a quotation precheck for dependent-arrow notation; elaboration still checks its type.
set_option quotPrecheck false in
@[renders_as r"\mathcal T^{\le #1}(\mathbb R^{#2})" (priority := 2000)]
scoped notation "tensorFieldFamilies(" m "," d ")" =>
  (j : Fin (m + 1)) → (Fin j → Fin d) → Space d → ℝ

/-- The order-$j$ weak derivative array of $w$ on an open set $U$, indexed by ordered coordinate
tuples. Each entry satisfies integration by parts against smooth compactly supported tests. At
order zero, its unique entry is $w$ almost everywhere. -/
@[tex_notation r"@D@=D^{@j@}@w@\text{ weakly on }@U@"]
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
@[tex_notation r"[@f@]_{@σ@,@r@;@U@}"]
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
@[tex_notation r"\lVert @w@\rVert_{W^{@s@,@ξ@}(@U@)}"]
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
@[tex_notation r"\lVert @b@\rVert^{\mathrm{sc}}_{-@s@,@p@;@U@}"]
def scalarTestNegativeSobolevSize {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (U : Set (Space d)) (b : Space d → F)
    (s p : ℝ) : ℝ≥0∞ :=
  ⨆ (g : Space d → ℝ) (_ : MemLp g ⊤ (volume.restrict U))
    (_ : sobolevSlobodeckijNorm U s (p / (p - 1)) g ≤ 1),
    ‖∫ x in U, g x • b x‖ₑ

end Sobolev

end AnalysisDefs.Analysis
