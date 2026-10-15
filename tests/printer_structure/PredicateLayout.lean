import LeanPrint.Mathematics
import LeanPrint.SpaceHierarchy

open Lean Meta Elab Command Term LeanTeX MathPresentation

private partial def layoutShape : PredicateLayout → String
  | .leaf _ => "leaf"
  | .conjunction parts => "and(" ++ String.intercalate "," (parts.toList.map layoutShape) ++ ")"
  | .scope _ body => "scope(" ++ layoutShape body ++ ")"
  | .implication premise body => "implies(" ++ layoutShape premise ++ "," ++ layoutShape body ++ ")"

elab "#predicate_shape " term:term " is " expected:str : command => do
  let shape ← runTermElabM fun _ => do
    let expression ← elabTerm term none
    synthesizeSyntheticMVarsNoPostponing
    let expression ← instantiateMVars expression
    return layoutShape (← ((predicateLayout expression).run {}).run' {})
  unless shape == expected.getString do
    throwError "Expected predicate shape {expected.getString}, got {shape}"

#predicate_shape (∀ x : Nat, x = 0 → x = 1 ∧ x = 2) is "scope(implies(leaf,and(leaf,leaf)))"
#predicate_shape (∀ n : Nat, ∀ i : Fin n, i.val < n) is "scope(scope(leaf))"
#predicate_shape (∃ x : Nat, x = 0 ∧ ∀ y : Nat, y = x → y = 0) is "scope(and(leaf,scope(implies(leaf,leaf))))"

section
variable (p q r s : Prop) (dependent : p → Prop)
#predicate_shape (∀ h : p, dependent h ∧ q) is "scope(and(leaf,leaf))"
#predicate_shape ((p ∨ (q ∧ r)) ∧ s) is "and(leaf,leaf)"
#predicate_shape (p ∨ (q ∧ r)) is "leaf"
#predicate_shape (¬ (p ∧ q)) is "leaf"
#predicate_shape ((p ∧ q) → (r ∧ s)) is "implies(and(leaf,leaf),and(leaf,leaf))"
end

private partial def localTargets : Tex → Array FVarId
  | .text _ | .fallback _ _ => #[]
  | .append left right => localTargets left ++ localTargets right
  | .reference ref body =>
    let ids := localTargets body
    match ref.identity with
    | .local id => #[id] ++ ids
    | _ => ids

elab "#predicate_identity " term:term : command => do
  runTermElabM fun _ => do
    let expression ← elabTerm term none
    synthesizeSyntheticMVarsNoPostponing
    let expression ← instantiateMVars expression
    let layout ← withOptions (·.setBool `LeanTeX.navigation true) <|
      ((predicateLayout expression).run {}).run' {}
    let targets := localTargets layout.render
    unless targets.size ≥ 3 && targets.all (· == targets[0]!) do
      throwError "The introduction and repeated scoped uses must share one actual local identity"

#predicate_identity (∀ x : Nat, x = 0 → x = 1 ∧ x = 2)

elab "#additive_rows " term:term " count " expected:num : command => do
  let rows ← runTermElabM fun _ => do
    let expression ← elabTerm term none
    synthesizeSyntheticMVarsNoPostponing
    let expression ← instantiateMVars expression
    ((additiveRows expression).run {}).run' {}
  unless rows.size == expected.getNat do
    throwError "Expected {expected.getNat} additive rows, got {rows.size}"

section
variable (a b c d : ℝ)
#additive_rows (a - b - c) count 3
#additive_rows (a - (b - c)) count 2
#additive_rows ((a - b) + (c - d)) count 3
variable [HSub ℝ ℝ ℝ]
#additive_rows (a - b - c) count 1
end

section
variable (a b c : ℝ)
attribute [local tex_name "minus"] HSub.hSub
#additive_rows (a - b - c) count 1
end

/-- Authored nodes are opaque to physical predicate decomposition and retain
exactly the ordinary printer's typed composition. -/
elab "#predicate_authored " term:term : command => do
  runTermElabM fun _ => do
    let expression ← elabTerm term none
    synthesizeSyntheticMVarsNoPostponing
    let expression ← instantiateMVars expression
    let (layout, ordinary) ← ((do
      let layout ← predicateLayout expression
      let ordinary ← latexPP expression
      pure (layout, ordinary) : LatexPrinterM _).run {}).run' {}
    unless layoutShape layout == "leaf" && layout.render.plain == ordinary.render.1.plain do
      throwError "Authored predicate presentation changed: {layout.render.plain}; expected {ordinary.render.1.plain}"

#predicate_authored (True : Prop)
#predicate_authored ((True ∧ False) : Prop)
section
@[renders_as "CUSTOM(#1,#2)"] local notation:35 p:36 " ⋏ " q:36 => And p q
#predicate_authored (True ⋏ False)
end
section
attribute [local tex_name "CONJ"] And
#predicate_authored (True ∧ False)
end

-- A short quantified set stays a mathematical definition; splitting its
-- header used to cause the exporter to choose a verbose structural view.
run_elab do
  let short ← elabTerm (← `(term| {x : ℝ | ∀ i : Fin 3, x < i.val})) none
  let long ← elabTerm (← `(term| {x : ℝ | ∃ y : ℝ, x = y ∧ y > 0})) none
  synthesizeSyntheticMVarsNoPostponing
  let short ← instantiateMVars short
  let long ← instantiateMVars long
  let shortTex ← run_latexPP short {}
  let longTex ← run_latexPP long {}
  if shortTex.contains "aligned" then
    throwError "Single-line quantified set was stacked: {shortTex}"
  unless longTex.contains "aligned" do
    throwError "Multiline witness set lost its scope layout: {longTex}"
  let shortScope ← ((mathematicalDefinitionScope short).run {}).run' {}
  let longScope ← ((mathematicalDefinitionScope long).run {}).run' {}
  unless shortScope.isNone && longScope.isSome do
    throwError "Compact and multiline set definitions were not distinguished"
