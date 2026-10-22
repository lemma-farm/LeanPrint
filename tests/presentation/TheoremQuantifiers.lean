import LeanPrint.Mathematics
import LeanPrint.Compiler
import Mathlib.Tactic.NormNum

/-! Quantifier conventions must preserve binding order and every hypothesis.
These closed, proved examples exercise the same capture route as a publication. -/
open Lean LeanPrint LeanPrint.Compiler

namespace TheoremQuantifiers

set_option LeanPrint.compact true

theorem positiveWitnesses : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ x : ℝ, C * κ * x = x := by
  refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
  intro x
  simp

theorem positiveThenUnrelated : ∃ C κ : ℝ, 0 < C ∧ C * κ = 1 ∧ 0 < κ := by
  exact ⟨1, 1, by norm_num, by norm_num, by norm_num⟩

theorem crossWitness : ∃ C κ : ℝ, C < κ + 1 ∧ C + κ = 0 := by
  exact ⟨0, 0, by norm_num, by norm_num⟩

theorem positiveMember : ∃ C : ℝ, 0 < C ∧ C ∈ Set.Icc 0 1 ∧ C = 1 := by
  exact ⟨1, by norm_num, by norm_num, rfl⟩

theorem positiveFunctions : ∃ C : ℝ, ∃ f : ℝ → ℝ → ℝ,
    0 < C ∧ (∀ x y, 0 < f x y) ∧ ∀ x y, f x y = C := by
  exact ⟨1, fun _ _ => 1, by norm_num, by intros; norm_num, by intros; rfl⟩

theorem nonnegativeFunction : ∃ f : ℝ → ℝ,
    (∀ x, 0 ≤ f x) ∧ f 0 = 0 := by
  exact ⟨fun _ => 0, by intro; exact le_rfl, rfl⟩

theorem positiveThreeArguments : ∃ f : ℝ → ℝ → ℝ → ℝ,
    (∀ s ρ R, 0 < f s ρ R) ∧ f 0 0 0 = 1 := by
  exact ⟨fun _ _ _ => 1, by intros; norm_num, rfl⟩

theorem guardedFunction : ∃ f : ℝ → ℝ,
    (∀ x, 0 < x → 0 < f x) ∧ f 0 = 0 := by
  exact ⟨id, by intro x hx; exact hx, rfl⟩

def customFunctionOrder (f : ℝ → ℝ) (order : LT ℝ)
    (_h : ∀ x, @LT.lt ℝ order 0 (f x)) : Prop := True

def dependentFunction (f : (x : ℝ) → {y : ℝ // y = x} → ℝ)
    (_h : ∀ x y, 0 < f x y) : Prop := True

def partialFunction (f : ℝ → ℝ → ℝ) (_h : ∀ x, 0 < f x 0) : Prop := True

theorem boundedUniversal : ∀ n : ℕ, 2 ≤ n → n + 0 = n := by
  intro n _
  simp

theorem nonzeroUniversal : ∀ x : ℝ, x ≠ 0 → x / x = 1 := by
  intro x hx
  exact div_self hx

theorem dependentNonzero : ∀ x : ℝ, ∀ h : x ≠ 0, h = h := by
  intro _ _
  rfl

theorem membershipUniversal : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ≤ 1 := by
  intro _ hx
  exact hx.2

private partial def allTex : Core.PlannedLogical → String
  | .formula f => f.tex
  | .scope _ _ bs _ body _ _ => String.intercalate " " (bs.toList.map (·.tex)) ++ " " ++ allTex body
  | .assumption _ bs premises _ body => String.intercalate " " (bs.toList.map (·.tex)) ++
      String.intercalate " " (premises.toList.map allTex) ++ allTex body
  | .letBindings _ bs body => String.intercalate " " (bs.toList.map (·.tex)) ++ allTex body
  | .group _ _ children => String.intercalate " " (children.toList.map allTex)

run_elab do
  let positive ← compileDeclaration { name := ``positiveWitnesses, occurrenceId := "positive" }
  let .scope _ false witnesses _ after _ join := positive.declaration.body
    | throwError "Existential witnesses lost their scope"
  unless witnesses.size == 2 && witnesses[0]!.tex.contains "C" && witnesses[1]!.tex.contains "\\kappa" do
    throwError "Witness order or identities changed"
  unless witnesses.all (fun b => b.tex.contains "<" || b.tex.contains ">") do
    throwError "Both positivity constraints must be attached to their witnesses: {witnesses.map (·.tex)}"
  unless join do throwError "Short existential and universal introductions should flow together"
  let .scope _ false universals _ conclusion _ _ := after
    | throwError "The universal body must remain after the existential witnesses"
  unless universals.size == 1 do throwError "The universal binder changed"
  let cId := witnesses[0]!.id
  let kId := witnesses[1]!.id
  let xId := universals[0]!.id
  unless !cId.isEmpty && !kId.isEmpty && !xId.isEmpty &&
      cId != kId && cId != xId && kId != xId do
    throwError "Witness and universal binder identities changed"
  let .formula equation := conclusion
    | throwError "The universal conclusion was changed"
  unless equation.references.contains cId && equation.references.contains kId &&
      equation.references.contains xId do
    throwError "The conclusion lost a quantified binder reference"
  let barrier ← compileDeclaration { name := ``positiveThenUnrelated, occurrenceId := "barrier" }
  let .scope _ false bs _ _ _ barrierJoin := barrier.declaration.body
    | throwError "Missing existential scope"
  if barrierJoin then throwError "A conjunction boundary became a quantifier join"
  -- The intervening product identity is not a restriction on one witness.
  -- Keep it and the later positivity in the body instead of crossing that claim.
  unless (allTex barrier.declaration.body).contains "1" do
    throwError "The equality restriction disappeared"
  unless bs.size == 2 do throwError "Witness count changed"
  if bs[1]!.tex.contains "<" || bs[1]!.tex.contains ">" then
    throwError "A restriction crossed an unrelated claim"
  let cross ← compileDeclaration { name := ``crossWitness, occurrenceId := "cross" }
  let .scope _ false crossBindings _ _ _ _ := cross.declaration.body
    | throwError "Missing cross-witness scope"
  unless crossBindings.size == 2 && !crossBindings[0]!.tex.contains "<" &&
      crossBindings[1]!.tex.contains "<" do
    throwError "A restriction was placed before all of its referenced witnesses"
  let member ← compileDeclaration { name := ``positiveMember, occurrenceId := "positive-member" }
  let .scope _ false memberBindings _ _ _ _ := member.declaration.body
    | throwError "Missing positive membership scope"
  unless memberBindings.size == 1 &&
      memberBindings[0]!.tex.contains "\\mathbb R_{>0}" &&
      memberBindings[0]!.tex.contains "C \\in [0,1]" do
    throwError "Positive-real domain or interval membership disappeared: binder={memberBindings.map (·.tex)}"
  let functions ← compileDeclaration { name := ``positiveFunctions, occurrenceId := "functions" }
  let .scope _ false functionBindings _ functionBody _ _ := functions.declaration.body
    | throwError "Missing positive function witnesses"
  unless functionBindings.size == 2 &&
      functionBindings[1]!.tex == "f : \\mathbb R \\to \\mathbb R \\to \\mathbb R_{>0}" do
    throwError "All-arguments strict positivity was not attached to the function witness"
  unless functionBindings[1]!.originalBinding.sources.any (fun source =>
      (source.getObjValAs? String "tex").toOption.any (·.contains "\\forall")) do
    throwError "Positive-function abbreviation lost the original universal condition"
  let .scope _ false _ _ _ _ _ := functionBody
    | throwError "The all-arguments conclusion was changed by positivity folding"
  let nonnegative ← compileDeclaration { name := ``nonnegativeFunction, occurrenceId := "nonnegative" }
  let .scope _ false nonnegativeBindings _ _ _ _ := nonnegative.declaration.body
    | throwError "Missing nonnegative function witness"
  unless nonnegativeBindings[0]!.tex == "f : \\mathbb R \\to \\mathbb R_{\\geq 0}" do
    throwError "Nonnegative function was strengthened to a positive function"
  let three ← compileDeclaration { name := ``positiveThreeArguments, occurrenceId := "three" }
  let .scope _ false threeBindings _ _ _ _ := three.declaration.body
    | throwError "Missing three-argument function witness"
  unless threeBindings[0]!.tex ==
      "f : \\mathbb R \\to \\mathbb R \\to \\mathbb R \\to \\mathbb R_{>0}" do
    throwError "Positive-function abbreviation changed its arity or retained a raw quantifier"
  let guarded ← compileDeclaration { name := ``guardedFunction, occurrenceId := "guarded" }
  let .scope _ false guardedBindings _ _ _ _ := guarded.declaration.body
    | throwError "Missing guarded function witness"
  if guardedBindings[0]!.tex.contains "<" then
    throwError "Guarded positivity was moved into an unconditional binder restriction"
  for name in [``customFunctionOrder, ``dependentFunction, ``partialFunction] do
    Lean.Meta.forallTelescope (← getConstInfo name).type fun xs _ => do
      let condition ← Lean.Meta.inferType xs.back!
      let (presentation, _) ←
        ((MathPresentation.mathematicalRestrictionBinder condition).run {}).run {}
      if (presentation.bind (·.replacement)).isSome then
        throwError "Positive-codomain abbreviation generalized across {name}"
  let bounded ← compileDeclaration { name := ``boundedUniversal, occurrenceId := "bounded" }
  let .scope _ false bs _ _ _ _ := bounded.declaration.body
    | throwError "Missing bounded universal scope"
  let tex := bs[0]!.tex
  unless tex.contains "\\in" && tex.contains "\\text{ with }" do
    throwError "The domain must precede the scalar bound: {tex}"
  if tex.startsWith "n \\geq" then throwError "Bound-first binder was retained"
  let nonzero ← compileDeclaration { name := ``nonzeroUniversal, occurrenceId := "nonzero" }
  let .scope _ false _ _ nonzeroBody _ _ := nonzero.declaration.body
    | throwError "Missing nonzero universal scope"
  if let .assumption .. := nonzeroBody then
    throwError "Nonzero restriction was not incorporated into the binder"
  let dependent ← compileDeclaration { name := ``dependentNonzero, occurrenceId := "dependent" }
  let .scope _ false _ _ dependentBody _ _ := dependent.declaration.body
    | throwError "Missing dependent-proof universal scope"
  let .scope _ true _ _ _ _ _ := dependentBody
    | throwError "A proof-dependent restriction was absorbed into the ordinary binder"
  let membership ← compileDeclaration { name := ``membershipUniversal, occurrenceId := "membership" }
  unless (allTex membership.declaration.body).contains "\\in" do
    throwError "Interval membership was lost"

/-- Standard unary restrictions belong beside their bound variables. -/
theorem evenIndices (N : ℕ) (_hN : 2 ≤ N) (h : Even N) : Even N := h
theorem finiteIndexSet (Z : Finset ℕ) (h : Z.Nonempty) : Z.Nonempty := h
theorem probabilityLaw (P : MeasureTheory.Measure ℝ)
    (h : MeasureTheory.IsProbabilityMeasure P) : MeasureTheory.IsProbabilityMeasure P := h

run_elab do
  for (name, expected) in [(``evenIndices, "even"), (``finiteIndexSet, "nonempty"),
      (``probabilityLaw, "probability measure")] do
    let rendered ← compileDeclaration { name, occurrenceId := name.toString }
    let .scope _ false binders _ body _ _ := rendered.declaration.body
      | throwError "Missing restricted scope for {name}"
    unless binders.any (fun b => b.tex.contains expected) do
      throwError "Restriction was detached from its binder: {name}"
    if let .scope _ true .. := body then
      throwError "Restriction remained a separate premise: {name}"

end TheoremQuantifiers
