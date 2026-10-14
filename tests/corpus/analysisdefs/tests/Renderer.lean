import Math
import LeanPrint.Export

open Lean Meta Elab Command Term

tex_section "Generic regression cases"

elab "#renders " t:term " contains " needle:str : command => do
  let rendered ← liftTermElabM do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    LeanTeX.run_latexPP (← instantiateMVars e) { familySubscripts := false, allowShadowing := false }
  unless (rendered.splitOn needle.getString).length > 1 do
    throwError "Expected {needle.getString} in {rendered}"

elab "#renders " t:term " excludes " needle:str : command => do
  let rendered ← liftTermElabM do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    LeanTeX.run_latexPP (← instantiateMVars e) { familySubscripts := false, allowShadowing := false }
  if (rendered.splitOn needle.getString).length > 1 then
    throwError "Did not expect {needle.getString} in {rendered}"

#renders (fun (a b c : ℝ) => (a + b) * c) contains "(a + b)"

-- Native function subtraction is already pointwise, without a renderer rewrite.
example {X V : Type*} [Sub V] (f g : X → V) :
    (fun x => f x - g x) = f - g := rfl

open AnalysisDefs AnalysisDefs.Analysis in
example (u : SpaceTime 3 → ℝ) (s t : ℝ) :
    (fun x => u (x, s) - u (x, t)) =
      SpaceTime.spaceSlice u s - SpaceTime.spaceSlice u t := rfl

#renders (fun (u : ℝ × ℕ → ℝ) (s t : ℕ) =>
    (fun x => u (x, s)) - (fun x => u (x, t))) contains "u(\\cdot,s) - u(\\cdot,t)"
#renders (fun (u : ℕ × ℝ → ℝ) (n : ℕ) => Continuous (fun t => u (n, t)))
    contains "u(n,\\cdot)"
#renders (fun (u : ℝ × ℝ → ℝ) => fun x => u (x, x)) excludes "\\cdot"
#renders (fun (u : ℝ × ℝ → ℝ) => fun x => u (x, x + 1)) excludes "\\cdot"

-- Generic Euclidean indices carry no physical-axis semantics. Cartesian names
-- belong to the explicitly Cartesian AnalysisDefs derivative operators.
#renders (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) contains "e_{0}"
#renders (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) contains "e_{1}"
#renders (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) contains "e_{2}"
#renders (EuclideanSpace.single (5 : Fin 7) (1 : ℝ)) contains "e_{5}"
#renders (EuclideanSpace.single (0 : Fin 3) (2 : ℝ)) contains "2\\,e_{0}"
#renders (fun (n : ℕ) (i : Fin n) => EuclideanSpace.single i (1 : ℝ)) contains "e_{i}"
#renders (fun (f : AnalysisDefs.Space 3 → ℝ) (p : AnalysisDefs.Space 3) =>
    AnalysisDefs.Analysis.coordinateDerivative 0 f p) contains "\\partial_{x} f(p)"
#renders (fun (f : AnalysisDefs.Space 3 → ℝ) (p : AnalysisDefs.Space 3) =>
    AnalysisDefs.Analysis.coordinateDerivative 1 f p) contains "\\partial_{y} f(p)"
#renders (fun (f : AnalysisDefs.Space 3 → AnalysisDefs.Space 2) (p : AnalysisDefs.Space 3) =>
    AnalysisDefs.Analysis.coordinateDerivative 2 f p) contains "\\partial_{z} f(p)"
#renders (fun (f : AnalysisDefs.Space 3 → ℝ) (p : AnalysisDefs.Space 3) =>
    fderiv ℝ f p (EuclideanSpace.single (1 : Fin 3) 1)) contains "\\partial_{1} f(p)"
#renders (fun (f : AnalysisDefs.Space 3 → ℝ) (p : AnalysisDefs.Space 3) =>
    fderiv ℝ f p (EuclideanSpace.single (1 : Fin 3) 2)) excludes "\\partial_{y}"
#renders (fun (f : AnalysisDefs.SpaceTime 3 → ℝ) (p : AnalysisDefs.SpaceTime 3) =>
    AnalysisDefs.Analysis.spatialCoordinateDerivative 2 f p) contains "\\partial_{z} f(p)"
#renders (fun (p : AnalysisDefs.Space 3) => p 1) contains "p_{1}"

#renders (fun (N : ℕ) => Fin N) contains "[N]"
#renders (Fin 0) contains "[0]"
#renders (fun (h : ℝ → ℝ) (x : ℝ) => h^[3] x) excludes "\\partial"
#renders (fun (N : ℕ) => Fin (N + 1)) contains "[N + 1]"

open AnalysisDefs AnalysisDefs.Analysis in
#renders (fun (u : SpaceTime 1 → ℝ) (z : SpaceTime 1) =>
    spatialCoordinateDerivative 0 (spatialLaplacian u) z) contains "\\partial_{xxx} u(z)"
open AnalysisDefs AnalysisDefs.Analysis in
#renders (fun (u : SpaceTime 3 → ℝ) (z : SpaceTime 3) =>
    spatialCoordinateDerivative 0 (spatialLaplacian u) z) contains "\\Delta_x"
open AnalysisDefs AnalysisDefs.Analysis in
#renders (fun (u : SpaceTime 3 → ℝ) (z : SpaceTime 3) =>
    spatialCoordinateDerivative 0 (spatialLaplacian u) z) excludes "\\partial_{xxx}"
open AnalysisDefs AnalysisDefs.Analysis in
#renders (fun (u : Space 3 → ℝ) (z : Space 3) =>
    coordinateDerivative 1 (coordinateDerivative 1 u) z) contains "\\partial_{yy} u(z)"
open AnalysisDefs AnalysisDefs.Analysis in
#renders (fun (u : Space 3 → ℝ) (z : Space 3) =>
    (coordinateDerivative (2 : Fin 3))^[3] u z) contains "\\partial_{zzz} u(z)"
open AnalysisDefs AnalysisDefs.Analysis in
#renders (fun (u : SpaceTime 1 → ℝ) (z : SpaceTime 1) =>
    (spatialCoordinateDerivative (0 : Fin 1))^[4] u z) contains "\\partial_{xxxx} u(z)"
open AnalysisDefs AnalysisDefs.Analysis in
#renders (fun (u : Space 3 → ℝ) (z : Space 3) =>
    (coordinateDerivative (0 : Fin 3))^[8] u z) contains "\\partial^{8}_{x} u(z)"
open AnalysisDefs AnalysisDefs.Analysis in
#renders (fun (u : Space 3 → ℝ) (z : Space 3) =>
    coordinateDerivative 0 (coordinateDerivative 1 u) z) excludes "\\partial_{xx}"

-- The one-dimensional Laplacian really is the xx component of the second
-- differential; this identity comes from Mathlib's orthonormal-basis formula.
open AnalysisDefs in
example (f : Space 1 → ℝ) (x : Space 1) :
    Laplacian.laplacian f x = iteratedFDeriv ℝ 2 f x
      ![EuclideanSpace.single (0 : Fin 1) 1, EuclideanSpace.single (0 : Fin 1) 1] := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 1) ℝ)]
  simp [EuclideanSpace.basisFun_apply]

open AnalysisDefs AnalysisDefs.Analysis in
example {d : ℕ} (i : Fin d) (u : SpaceTime d → ℝ) (z : SpaceTime d) :
    spatialCoordinateDerivative i u z = spatialDerivative u z (EuclideanSpace.single i 1) := rfl

#renders (fun (f : ℝ → ℝ) => AnalysisDefs.Analysis.h1Norm f)
    contains "\\|f\\|_{H^1(\\mathbb R)}"
#renders (fun (f : ℝ → ℝ) => AnalysisDefs.Analysis.h1Norm f) excludes "L^{2}"
#renders (fun (f : ℝ → ℝ) (U : Set ℝ) => AnalysisDefs.Analysis.h1Norm f U)
    contains "\\|f\\|_{H^1(U)}"
#renders (fun (f : ℝ → ℝ) (U : Set ℝ) (mu : MeasureTheory.Measure ℝ)
    [mu.IsAddHaarMeasure] => AnalysisDefs.Analysis.h1Norm f U mu)
    contains "H^1(U;\\mathit{mu})"

-- Expansion is a generic scoped declaration attribute, independent of mathematics.
@[tex_name "J"] def PresentationJoined (a b : ℕ) := a + b
section ExpandedDefinition
attribute [local tex_expand] PresentationJoined
#renders (PresentationJoined 2 3) contains "2 + 3"
end ExpandedDefinition
#renders (PresentationJoined 2 3) contains "J"

@[tex "An expanded definition", tex_name "W", tex_expand]
def ExpandedWeighted (a b : ℕ) := 2 * a + b
#renders (ExpandedWeighted 3 7) contains "2 \\cdot 3 + 7"
#renders (fun (a b c : ℝ) => a - (b - c)) contains "(b - c)"
#renders (fun (f : ℝ → ℝ) (x : ℝ) => (f (x + 1))^2) contains "f(x + 1)^{2}"
#renders (fun (f : ℝ → ℝ) (x : ℝ) => (f (x + 1))^2) excludes "(f(x + 1))"
#renders (fun (r : ℝ) => ENNReal.ofReal r) contains "(r)_{+}"
#renders (EuclideanSpace ℝ (Fin 7)) contains "7"
#renders (Set.univ : Set ℝ) contains "\\mathbb R"
#renders (Set.univ : Set (AnalysisDefs.Space 7)) contains "\\mathbb R^{7}"
#renders (Set.univ : Set (AnalysisDefs.SpaceTime 1)) contains "\\mathbb R^{1}\\times\\mathbb R"
#renders (fun (X : Type) => (Set.univ : Set X)) contains "\\mapsto X"
#renders (fun (U : Set ℝ) => U) excludes "\\mapsto \\mathbb R"
#renders (fun (u : AnalysisDefs.SpaceTime 7 → ℝ) (t : ℝ) =>
    AnalysisDefs.SpaceTime.spaceSlice u (t + 1)) contains "u(\\cdot,t + 1)"
#renders (fun (u : AnalysisDefs.SpaceTime 7 → ℝ) (t : ℝ) (x : AnalysisDefs.Space 7) =>
    AnalysisDefs.SpaceTime.spaceSlice u t x) contains "u(x,t)"
#renders (fun (u : ℝ → ℝ) (Du : ℝ → (ℝ →L[ℝ] ℝ)) =>
    AnalysisDefs.Analysis.HasWeakDerivativeOn Set.univ u Du)
    contains "\\text{ is the weak derivative of }u\\text{ in }\\mathbb R"
#renders (fun (U : Set ℝ) (u : ℝ → ℝ) (Du : ℝ → (ℝ →L[ℝ] ℝ))
    (mu : MeasureTheory.Measure ℝ) [MeasureTheory.Measure.IsAddHaarMeasure mu] =>
    AnalysisDefs.Analysis.HasWeakDerivativeOn U u Du mu)
    contains "\\text{ in }U\\text{ with respect to }\\mathit{mu}"
#renders (fun (u : AnalysisDefs.SpaceTime 1 → ℝ)
    (Du : AnalysisDefs.SpaceTime 1 → (AnalysisDefs.Space 1 →L[ℝ] ℝ)) (t : ℝ) =>
    AnalysisDefs.Analysis.HasWeakDerivativeOn Set.univ
      (AnalysisDefs.SpaceTime.spaceSlice u t) (AnalysisDefs.SpaceTime.spaceSlice Du t))
    contains "\\text{ is the weak derivative of }u(\\cdot,t)\\text{ in }\\mathbb R^{1}"
#renders (fun (U : Set (AnalysisDefs.Space 7)) (I : Set ℝ)
    (u : AnalysisDefs.SpaceTime 7 → ℝ)
    (Du : AnalysisDefs.SpaceTime 7 → (AnalysisDefs.Space 7 →L[ℝ] ℝ)) =>
    AnalysisDefs.Analysis.HasWeakSpatialDerivativeOn U I u Du)
    contains "\\text{For almost every }t \\in I"
#renders (fun (g : EuclideanSpace ℝ (Fin 7) × ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin 7) × ℝ) =>
      gradient (fun x => g (x, z.2)) z.1) contains "\\nabla_x "
#renders (fun (g : EuclideanSpace ℝ (Fin 7) × ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin 7) × ℝ) =>
      fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 7) => g (x, z.2 + 1)) z.1) excludes "D_x "
#renders (fun (g : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × ℝ) =>
      fderiv ℝ (fun t : ℝ => g (z.1, t)) z.2 1) contains "\\partial_t "
#renders (fun (mu : MeasureTheory.Measure ℝ) =>
    MeasureTheory.integral mu (fun x : ℝ => x^2)) contains "\\mathrm d\\mathit{mu}(x)"
#renders (fun (mu : MeasureTheory.Measure ℝ) =>
    MeasureTheory.MemLp (fun x : ℝ => x) 3 mu) contains "\\mathit{mu}"
#renders (fun (g : ℝ → ℝ) => MeasureTheory.MemLp g 2 MeasureTheory.volume)
    contains "L^{2}(\\mathbb R)"
#renders (fun (g : ℝ → ℝ) =>
    Filter.Eventually (fun x => g x = 0) (MeasureTheory.ae MeasureTheory.volume))
    contains "\\in \\mathbb R"
#renders (fun (g : ℝ → ℝ) (a b : ℝ) => Filter.Tendsto g (nhds a) (nhds b))
    contains "t\\to a"
open scoped Topology in
#renders (fun (g : ℝ → ℝ) => Filter.limsup g (nhdsWithin 2 (Set.Ioi 2))) contains "\\limsup_{r\\to 2^{+}} g(r)"
#renders (fun (x : ℝ) => Real.sin x) contains "\\sin(x)"
#renders (fun (x : ℝ) => Real.exp x) contains "e^{x}"
#renders (fun (x : ℝ) => Real.sqrt x) contains "\\sqrt{x}"
#renders (fun (g : ℝ → ℝ) (x : ℝ) => deriv^[4] g x) contains "g^{(4)}(x)"
#renders (fun (g : ℝ → ℝ) (x : ℝ) => deriv g x) contains "g^{\\prime}(x)"
#renders (fun (g : ℝ → ℝ) => g^[4]) excludes "\\prime"
#renders (fun (g : ℝ → ℝ) (a b : ℝ) =>
    Filter.Tendsto g (nhdsWithin a (Set.Iio a)) (nhds b)) contains "t\\to a^{-}"
#renders (fun (g : ℝ → ℝ) (a b : ℝ) =>
    Filter.Tendsto g (nhdsWithin a (Set.Ioi (a + 1))) (nhds b)) excludes "\\downarrow"
#renders (fun (g : ℝ → ℝ) (mu : MeasureTheory.Measure ℝ) =>
    MeasureTheory.Integrable g mu) contains "\\mathit{mu}"
#renders (fun (g : ℝ → ℝ) (U : Set ℝ) (mu : MeasureTheory.Measure ℝ) =>
    AnalysisDefs.Analysis.aeHolderNormOn U g 1 mu) contains ";\\mathit{mu}"
#renders (AnalysisDefs.SpaceTime 7) contains "\\mathbb R^{7}"
#renders (fun (u : ℝ → ℝ → AnalysisDefs.Space 2) (x t : ℝ) =>
    AnalysisDefs.RealSpaceTime.timeDerivative u x t) contains "\\partial_t u(x,t)"
#renders (fun (u : ℝ → ℝ → ℝ) (x t : ℝ) =>
    AnalysisDefs.RealSpaceTime.spatialLaplacian u x (t + 1)) contains "\\partial_{xx} u(x,t + 1)"
example (u : ℝ → ℝ → AnalysisDefs.Space 2) (x t : ℝ) :
    AnalysisDefs.RealSpaceTime.timeDerivative u x t = deriv (u x) t := rfl
example (u : ℝ → ℝ → AnalysisDefs.Space 2) (x t : ℝ) :
    AnalysisDefs.RealSpaceTime.spatialLaplacian u x t =
      deriv (deriv (fun y => u y t)) x := rfl
#renders (AnalysisDefs.Parabolic.hausdorffMeasure 7 2) contains "\\mathrm{par},\\mathbb R^{7}"
#renders (fun (g : ℝ → ℝ) => AnalysisDefs.Analysis.Near (0 : ℝ)
    (fun f U => ∀ x ∈ U, 0 ≤ f x) g) contains "g(x)"
#renders (fun (g : ℝ → ℝ) => AnalysisDefs.Analysis.Near (0 : ℝ)
    (fun f U => ∀ x ∈ U, 0 ≤ f x) g) excludes "\\mapsto \\forall"

-- Infinite-dimensional trace must not be silently called a Hilbert--Schmidt norm.
#renders (fun (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (A : X →L[ℝ] X) => LinearMap.trace ℝ X
    (ContinuousLinearMap.toLinearMap ((ContinuousLinearMap.adjoint A).comp A)))
    contains "\\PrintUnsupported"

@[tex "An extensible record", tex_name "\\mathsf{Parcel}"]
structure Parcel where
  value : ℝ
  lower : 0 ≤ value
  /-- An added field must appear without editing the document writer. -/
  upper : value ≤ 1
attribute [tex_name "w"] Parcel.value
#renders (fun (a b : Parcel) => a.value + b.value) contains "w_{a}"
#renders (fun (a b : Parcel) => a.value + b.value) contains "w_{b}"

-- Inherited records keep the identity of the child receiver.
@[tex_name "\\mathsf{Extended}"]
structure Extended extends Parcel where
  extra : ℝ
#renders (fun (a b : Extended) => a.value + b.value) contains "w_{a}"
#renders (fun (a b : Extended) => a.value + b.value) contains "w_{b}"

-- Native attributes infer parameters and reject omission by parameter name.
/-- error: Notation for dropping drops parameter 'b' -/
#guard_msgs in
@[tex_notation "S(@a@)"]
def dropping (a b : ℝ) := a + b
@[tex_notation "S(@a@,@b@)"]
def pairScore (a b : ℝ) := a + b
#renders (pairScore 4 9) contains "S(4,9)"
#renders (pairScore 4) contains "\\mapsto S(4,b)"

-- Multi-constructor matches must never be presented as record destructuring.
#renders (fun (b : Bool) => match b with | true => (1 : ℝ) | false => 2)
    contains "\\PrintUnsupported"
#renders (fun (x : ℝ) => let y := x + 1; y * y) contains "\\text{let }y"

-- Ordinary Lean variable names drive both the binder and every occurrence.
#renders (fun (first : ℝ) => first + 1) contains "(\\mathit{first} : \\mathbb R) \\mapsto \\mathit{first}"
#renders (∀ first : ℝ, first = first) contains "\\forall \\mathit{first}"
#renders (∃ first : ℝ, first = 0) contains "\\exists \\mathit{first}"
#renders (MeasureTheory.integral MeasureTheory.volume (fun first : ℝ => first^2)) contains "\\mathrm d\\mathit{first}"

-- Native notation decorations retain the parser, RHS and ordinary Lean semantics.
section NativeNotation
@[renders_as r"\ensuremath{\mathcal V}"]
local notation "FiveSpace" => EuclideanSpace ℝ (Fin 5)
@[renders_as r"\ensuremath{L^2(#1,#2)}"]
local notation "L²(" α ", " E ")" =>
  MeasureTheory.Lp E 2 (MeasureTheory.volume : MeasureTheory.Measure α)
#renders FiveSpace contains "\\ensuremath{\\mathcal V}"
#renders (EuclideanSpace ℝ (Fin 6)) excludes "\\mathcal V"
#renders L²(ℝ, FiveSpace) contains "\\ensuremath{L^2(\\mathbb R,\\ensuremath{\\mathcal V})}"
#renders (MeasureTheory.Lp ℝ 3 (MeasureTheory.volume : MeasureTheory.Measure ℝ))
    excludes "\\ensuremath{L^2"
#renders (fun (mu : MeasureTheory.Measure ℝ) => MeasureTheory.Lp ℝ 2 mu)
    excludes "\\ensuremath{L^2"
-- Typed notation operands can be recovered under arbitrary declaration binders.
@[tex]
theorem nativeNotationParameters (α E : Type) [MeasureTheory.MeasureSpace α]
    [NormedAddCommGroup E] (f : L²(α, E)) : f = f := rfl
@[tex]
theorem nativeNotationFirst (x : FiveSpace) : x = x := rfl
example : L²(ℝ, FiveSpace) = MeasureTheory.Lp (EuclideanSpace ℝ (Fin 5)) 2
    (MeasureTheory.volume : MeasureTheory.Measure ℝ) := rfl
end NativeNotation

#renders (EuclideanSpace ℝ (Fin 5)) excludes "\\mathcal V"
section AnotherNotation
@[renders_as r"\ensuremath{\mathcal W}"]
local notation "SameSpace" => EuclideanSpace ℝ (Fin 5)
@[tex]
theorem nativeNotationSecond (x : SameSpace) : x = x := rfl
end AnotherNotation

/-- error: Rendering drops notation operand #2 -/
#guard_msgs in
@[renders_as "Pair(#1)"]
local notation "BadPair(" α "," β ")" => Prod α β

/-- error: Unknown notation operand #3 -/
#guard_msgs in
@[renders_as "Pair(#1,#2,#3)"]
local notation "BadIndex(" α "," β ")" => Prod α β

/-- Alternating quantifiers are intentionally unrelated to the demonstration paper. -/
@[tex "Alternating quantifiers"]
theorem alternating (x : ℝ) : ∃ y : ℝ, ∀ z : ℝ, ∃ w : ℝ, x+y = z+w := by
  refine ⟨0, fun z => ⟨x-z, ?_⟩⟩
  ring
/-- Each disjunct has its own existential scope. -/
@[tex "Independent branches"]
theorem branching (x : ℝ) : (∃ y : ℝ, y=x) ∨ (∀ z : ℝ, z=x) := by
  exact Or.inl ⟨x,rfl⟩
/-- Both directions should remain visible. -/
@[tex "Equivalence"]
theorem equivalence (x : ℝ) : x=0 ↔ 0=x := eq_comm
set_option linter.unusedVariables false in
/-- Duplicate binder names must acquire distinct printed names. -/
@[tex "Fresh binders"]
theorem shadowed : ∀ x : ℝ, ∃ y : ℝ, ∀ x : ℝ, ∃ y : ℝ, x=y := by
  exact fun _ => ⟨0, fun x => ⟨x,rfl⟩⟩

set_option linter.unusedVariables false in
/-- An unapplied predicate tests the complete-formula fallback within a scope. -/
@[tex "A higher-order predicate"]
theorem higherPredicate (predicate : ℝ → Prop) (h : Exists predicate) :
    ∃ x : ℝ, Exists predicate := by
  exact ⟨0, h⟩

/-- A definition needs no display-name annotation to use its Lean name. -/
@[tex]
def nativeDefault (t : ℝ) : ℝ :=
  let x := t + 1
  let y := x * x
  y + x

/-- Nested records, arbitrary field names, and dependent proof fields. -/
@[tex]
theorem nativeRecord (data : Extended) :
    let ⟨base, b⟩ := data
    let ⟨a, _low, _high⟩ := base
    let total := a + b
    0 ≤ a ∧ a ≤ 1 ∧ total = a + b := by
  rcases data with ⟨⟨a, low, high⟩, b⟩
  exact ⟨low, high, rfl⟩

/-- A local definition stays inside the existential it depends on. -/
@[tex]
theorem nativeScope (x : ℝ) : ∃ y : ℝ, let z := x + y; z = x := by
  exact ⟨0, add_zero x⟩

/-- Fresh names must avoid capture across nested local definitions. -/
@[tex]
theorem nativeShadow (x : ℝ) : let x := x+1; let x := x+1; x=x := by rfl

section HigherOrderNotation
@[renders_as r"\ensuremath{\mathcal M(#1,#2)}"]
local notation "mapped(" g ", " x ")" => List.map (fun t : ℝ => g t) [x]
#renders (fun (f : ℝ → ℝ) (a : ℝ) => mapped(f, a)) contains r"\mathcal M(f,a)"
#renders (fun (f : ℝ → ℝ) (a : ℝ) => List.map (fun t => f (t + 1)) [a]) excludes r"\mathcal M(f,a)"
end HigherOrderNotation

-- A function operand can be applied only after expanding a nested notation.
section NestedNotation
local notation "at(" f ", " x ")" => f x
@[renders_as r"\ensuremath{\mathcal N(#1,#2)}"]
local notation "nested(" g ", " x ")" => List.map (fun t : ℝ => at(g, t)) [x]
#renders (fun (f : ℝ → ℝ) (a : ℝ) => nested(f, a)) contains r"\mathcal N(f,a)"
#renders (fun (f : ℝ → ℝ) (a : ℝ) => List.map (fun t => f (t + 1)) [a]) excludes r"\mathcal N(f,a)"
end NestedNotation

-- Imported vocabulary can receive a document-local display without new aliases.
section LocalAttributes
attribute [local tex_name r"\mathsf{SineA}"] Real.sin
#renders (Real.sin 2) contains r"\mathsf{SineA}(2)"
@[tex]
theorem localAttributeFirst (x : ℝ) : Real.sin x = Real.sin x := rfl
end LocalAttributes
#renders (Real.sin 2) excludes "SineA"
section DifferentLocalAttributes
attribute [local tex_notation r"\mathsf{SineB}(@x@)"] Real.sin
#renders (Real.sin 2) contains r"\mathsf{SineB}(2)"
#renders Real.sin contains r"\mapsto"
#renders Real.sin contains r"\mathsf{SineB}(x)"
@[tex]
theorem localAttributeSecond (x : ℝ) : Real.sin x = Real.sin x := rfl
end DifferentLocalAttributes
#renders (Real.sin 2) excludes "SineB"

-- Constructor binder folding is type-generic and respects real source names.
@[tex]
def foldedProduct (z : ℝ × ℝ) : ℝ :=
  let ⟨a, b⟩ := z
  a + b

@[tex]
def reusedProduct (z : ℝ × ℝ) : ℝ :=
  let ⟨a, b⟩ := z
  a + z.1 + b

@[tex]
def dependentProduct (z : ℝ × ℝ) (_h : z.1 = z.1) : ℝ :=
  match (generalizing := false) z with
  | (a, b) => a + b

@[tex]
def discardedProduct (z : ℝ × ℝ) : ℝ :=
  let ⟨a, _⟩ := z
  a

set_option linter.unusedVariables false in
@[tex]
def shadowedProduct (a : ℝ) (z : ℝ × ℝ) : ℝ :=
  let ⟨a, b⟩ := z
  a + b

@[tex]
theorem universalProduct : ∀ z : ℝ × ℝ,
    let ⟨a, b⟩ := z
    a + b = b + a := by
  intro ⟨a, b⟩
  exact add_comm a b

@[tex]
theorem existentialProduct : ∃ z : ℝ × ℝ,
    let ⟨a, b⟩ := z
    a = b := ⟨(0, 0), rfl⟩

@[tex, tex_name r"\mathcal C"]
structure CertifiedPair where
  first : ℝ
  second : ℝ
  certificate : first = second

@[tex]
theorem certifiedPattern (w : CertifiedPair) :
    let ⟨p, u, _h⟩ := w
    p = u := by
  rcases w with ⟨p, u, h⟩
  exact h

@[tex, tex_name r"\mathcal D"]
structure DependentPayload where
  size : ℕ
  index : Fin size

@[tex]
theorem dependentPattern (w : DependentPayload) :
    let ⟨n, i⟩ := w
    n = n ∧ i = i := by
  rcases w with ⟨n, i⟩
  exact ⟨rfl, rfl⟩

@[tex]
theorem earlierProduct (z : ℝ × ℝ) (c : ℝ) :
    let ⟨a, b⟩ := z
    a + b + c = b + a + c := by
  rcases z with ⟨a, b⟩
  exact congrArg (· + c) (add_comm a b)

@[tex]
def coordinatesTwo (p : AnalysisDefs.Space 2) : ℝ :=
  let ⟨x, y⟩ := AnalysisDefs.Space.coordinates 2 p
  x + y

@[tex]
def coordinatesThree (p : AnalysisDefs.Space 3) : ℝ :=
  let ⟨x, y, z⟩ := AnalysisDefs.Space.coordinates 3 p
  x + y + z

@[tex]
def coordinatesSpaceTime (q : AnalysisDefs.SpaceTime 3) : ℝ :=
  let ⟨space, t⟩ := q
  let ⟨x, y, z⟩ := AnalysisDefs.Space.coordinates 3 space
  x + y + z + t

@[tex_name "T"]
def lossyCoordinates (p : ℝ × ℝ) : ℝ × ℝ := (p.1, 0)

/-- error: tex_coordinates requires an equivalence -/
#guard_msgs in
attribute [tex_coordinates] lossyCoordinates

@[tex]
def lossyPattern (p : ℝ × ℝ) : ℝ :=
  let ⟨x, y⟩ := lossyCoordinates p
  x + y

@[tex_coordinates, tex_name "E"]
def parameterizedCoordinates (_p : ℝ × ℝ) : (ℝ × ℝ) ≃ (ℝ × ℝ) := Equiv.refl _

@[tex]
def receiverDependentPattern (p : ℝ × ℝ) : ℝ :=
  let ⟨x, y⟩ := parameterizedCoordinates p p
  x + y

@[tex]
def discardedCoordinate (p : AnalysisDefs.Space 2) : ℝ :=
  let ⟨x, _⟩ := AnalysisDefs.Space.coordinates 2 p
  x

@[tex]
def coordinatesFour (p : AnalysisDefs.Space 4) : ℝ :=
  let ⟨a, b, c, d⟩ := AnalysisDefs.Space.coordinates 4 p
  a + b + c + d

example (n : ℕ) (p : AnalysisDefs.Space n) :
    (AnalysisDefs.Space.coordinates n).symm (AnalysisDefs.Space.coordinates n p) = p :=
  (AnalysisDefs.Space.coordinates n).symm_apply_apply p

@[tex "Shared structure destructuring"]
structure UnpackedBounds (data : ℝ × ℝ) : Prop
  unpack data as ⟨a, b⟩
where
  positive : 0 < a
  ordered : a ≤ b

@[tex "Bounded membership"]
def boundedMembership (s : Set ℝ) : Prop := ∀ x : ℝ, x ∈ s → x = x

@[tex "Membership of a different binder"]
def differentMembershipBinder (s : Set ℝ) : Prop := ∀ x y : ℝ, x ∈ s → x = y

@[tex "A retained dependent membership proof"]
def dependentMembershipProof (s : Set ℝ) : Prop :=
  ∀ x : ℝ, ∀ h : x ∈ s, h = h

#export_document pretty "output/pdf/renderer-tests.json" title "Generic regression cases"

@[tex "Literal identifiers"]
def literal_name_with_underscores (x : ℝ) : ℝ := x

#renders literal_name_with_underscores contains "\\mathrm{literal\\_name\\_with\\_underscores}"

-- Shared mathematical identifier convention; never a substring replacement.
#renders (fun (lam : ℝ) => lam + 1) contains "\\lambda"
#renders (fun (flame : ℝ) => flame + 1) excludes "\\lambda"

-- Set-builder delimiters size to their contents, including fractional bounds.
#renders ({x : ℝ | |x| < 1 / 2} : Set ℝ) contains "\\left\\{"
#renders ({x : ℝ | |x| < 1 / 2} : Set ℝ) contains "\\middle|"
#renders ({x : ℝ | |x| < 1 / 2} : Set ℝ) contains "\\right\\}"

#renders ({x : ℝ | ∃ y : ℝ, x = y ∧ |y| < 1 / 2} : Set ℝ) contains "\\begin{aligned}"
#renders ({x : ℝ | ∃ y : ℝ, x = y ∧ |y| < 1 / 2} : Set ℝ) contains "\\land"
#renders ({x : ℝ | |x| < 1 / 2} : Set ℝ) excludes "\\begin{aligned}"

-- Generic compact-set localization preserves the bound and the restricted measure.
open AnalysisDefs.Analysis MeasureTheory in
open scoped AnalysisDefs.Analysis in
#renders (fun (V : Set ℝ) (u : ℝ → ℝ) (mu : Measure ℝ) =>
    (OnCompacts[V] (fun v K => ∃ M : ℝ, ∀ᵐ x ∂mu.restrict K, v x ≤ M)) u)
    contains "\\exists"
open AnalysisDefs.Analysis MeasureTheory in
open scoped AnalysisDefs.Analysis in
#renders (fun (V : Set ℝ) (u : ℝ → ℝ) (mu : Measure ℝ) =>
    (OnCompacts[V] (fun v K => ∃ M : ℝ, ∀ᵐ x ∂mu.restrict K, v x ≤ M)) u)
    contains "\\mathit{mu}"
open AnalysisDefs.Analysis MeasureTheory in
open scoped AnalysisDefs.Analysis in
#renders (fun (V : Set ℝ) (u : ℝ → ℝ) (mu : Measure ℝ) =>
    (OnCompacts[V] (fun v K => ∃ M : ℝ, ∀ᵐ x ∂mu.restrict K, v x ≤ M)) u)
    excludes "\\PrintUnsupported"

#renders (fun (stress : EuclideanSpace ℝ (Fin 2)) => stress 0) contains "\\mathit{stress}_{0}"
#renders (fun (stress : EuclideanSpace ℝ (Fin 2)) => stress 0) excludes "\\mathit{stress}_{x}"
