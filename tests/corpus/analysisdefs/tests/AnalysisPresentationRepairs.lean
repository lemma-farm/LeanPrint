import LeanPrint.Presentation
import LeanPrint.Export

open Lean Meta Elab Command Term MeasureTheory
set_option LeanPrint.compact true

elab "#repair_render " t:term " contains " needle:str : command => do
  let text ← runTermElabM fun _ => do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    LeanTeX.run_latexPP (← instantiateMVars e) {}
  unless (text.splitOn needle.getString).length > 1 do
    throwError "Expected {needle.getString} in {text}"

-- Domain and codomain differ, so a swapped implicit parameter cannot pass.
section
variable (f : EuclideanSpace ℝ (Fin 3) → ℝ)
variable (μ : Measure (EuclideanSpace ℝ (Fin 3)))
variable (s : Set (EuclideanSpace ℝ (Fin 3)))
#repair_render (Integrable f) contains r"is integrable on }\mathbb R^{3}"
#repair_render (Integrable f μ) contains r"with respect to }\mu"
#repair_render (Integrable f μ) contains r"is integrable on }\mathbb R^{3}"
#repair_render (Integrable f (volume.restrict s)) contains r"is integrable on }s"
#repair_render (Integrable f (μ.restrict s)) contains r"on }s\text{ with respect to }\mu"
end

section
variable (S : Type) (s : Set ℝ)
#repair_render (¬ Nonempty S) contains r"S= \varnothing"
#repair_render (¬ s.Nonempty) contains r"s= \varnothing"
#repair_render (Nonempty S) contains r"S\ne\varnothing"
#repair_render (¬ ((1 : ℝ) ≤ 2)) contains r"\neg"
end

-- Constructor projections compute; unknown coordinates retain their projections.
#repair_render ((Set.univ : Set ℝ) ×ˢ (Set.Icc 0 1 : Set ℝ)) contains r"\mathbb R\times"
#repair_render (fun x y : ℝ => (x, y).1) contains "x"
#repair_render ((ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) contains r"\simeq"

elab "#repair_render " t:term " excludes " needle:str : command => do
  let text ← runTermElabM fun _ => do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    LeanTeX.run_latexPP (← instantiateMVars e) {}
  if (text.splitOn needle.getString).length > 1 then
    throwError "Unexpected {needle.getString} in {text}"

#repair_render (fun x y : ℝ => (x, y).1) excludes r"\pi"
#repair_render (fun x y : ℝ => (x, y).2) excludes r"\pi"
#repair_render (fun f : {_f : ℝ → ℝ // True} => f.val 0) contains "f(0)"
#repair_render (fun p : ℝ × ℝ => p.1) contains r"\pi_1"

private partial def jsonStrings : Json → String
  | .str value => value
  | .arr values => String.intercalate "\n" (values.toList.map jsonStrings)
  | .obj values => String.intercalate "\n" (values.toList.map (jsonStrings ∘ Prod.snd))
  | _ => ""

elab "#repair_logic " t:term " contains " needle:str : command => do
  let text ← liftTermElabM do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    let j ← ((LeanPrint.expression (← instantiateMVars e)).run {}).run' {}
    return jsonStrings (LeanPrint.Document.logicalTree j)
  unless (text.splitOn needle.getString).length > 1 do
    throwError "Expected {needle.getString} in {text}"

#repair_logic (∀ n : ℕ, 3 ≤ n → n + 1 > 3) contains "n \\geq 3"
#repair_logic (∀ n : ℕ, n < 3 → n + 1 ≤ 3) contains "n < 3"
#repair_logic (∀ a b c : ℝ, a ≤ b ∧ b < c) contains "a \\leq b < c"
#repair_logic (∀ a b c : ℝ, b ≥ a ∧ c > b) contains "a \\leq b < c"
#repair_logic (∀ ε : ℝ, ε > 0 → ε + 1 > 1) contains "> 0"
#repair_logic (∀ A B C : Set ℝ, A ≤ B ∧ B ≤ C) contains "A \\subseteq B \\subseteq C"
#repair_logic (∀ A B C : Set ℝ, A ≤ B → B ≤ C → A ≤ C) contains "A \\subseteq B \\subseteq C"

-- An explicitly supplied, nonstandard topology is a real parameter of the
-- space of continuous equivalences and cannot be suppressed by the notation.
run_elab do
  let e ← elabTerm (← `(term| (ℝ ≃L[ℝ] ℝ))) none
  let e ← instantiateMVars e
  let args := e.getAppArgs
  let topologyType ← inferType args[9]!
  withLocalDeclD `customTopology topologyType fun custom => do
    let customExpr := mkAppN e.getAppFn (args.set! 9 custom)
    let printed ← LeanTeX.run_latexPP customExpr {}
    unless (printed.splitOn "ContinuousLinearEquiv").length > 1 do
      throwError "Suppressed an unreconstructible topology: {printed}"

-- A bounded existential followed by a witness shares one scope, without a
-- detached bullet for membership or a second existence heading.
run_elab do
  let e ← elabTerm (← `(term| ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ x : ℝ, t < x)) none
  synthesizeSyntheticMVarsNoPostponing
  let j ← ((LeanPrint.expression (← instantiateMVars e)).run {}).run' {}
  let tree := LeanPrint.Document.logicalTree j
  let bindings := (tree.getObjValAs? (Array Json) "bindings").toOption.getD #[]
  unless bindings.size == 2 do throwError "Existential witnesses were split: {tree}"
  let body := (tree.getObjVal? "body").toOption.getD Json.null
  unless (body.getObjValAs? String "kind").toOption == some "formula" do
    throwError "Bounded membership became a separate clause: {tree}"
  unless ((jsonStrings bindings[0]!).splitOn "t \\in (0,1)").length > 1 do
    throwError "Lost bounded existential: {tree}"

-- Ordinary library operations retain their mathematical meaning. In particular,
-- finsum's zero-on-infinite-support convention is part of its displayed value.
#repair_render (setOf (fun x : ℝ => 0 < x)) contains r"\middle|"
#repair_render (fun f : ℝ → ℝ => Function.Even f) contains "is even"
#repair_render (fun f : ℝ → ℝ => Set.InjOn f (Set.Icc 0 1)) contains "injective on"
#repair_render (Decidable ((1 : ℝ) < 2)) contains "is decidable"
#repair_render (fun f : ℕ → ℝ => finsum f) contains "has finite support"
#repair_render (fun f : ℕ → ℝ => finsum f) contains "otherwise"
#repair_render (fun x : ℝ => (ascPochhammer ℝ 3).eval x) contains r"\prod"
#repair_render (fun p : Polynomial ℝ => p.eval 2) contains "p(2)"
#repair_render (ContinuousLinearMap.inl ℝ ℝ ℝ) contains r"\iota_1"
#repair_render ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)) contains r"\times"
#repair_render (fun f g : ℝ →ₗ[ℝ] ℝ => f.comp g) contains r"\circ"
#repair_render (fun f : ℝ →ₗ[ℝ] ℝ => f.toContinuousLinearMap) excludes "toContinuousLinearMap"
#repair_render (fun f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℝ) ℝ =>
  f.compContinuousLinearMap (fun _ => ContinuousLinearMap.id ℝ ℝ)) contains r"\mapsto"
#repair_render (fun f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℝ) ℝ =>
  f.compContinuousLinearMap (fun _ => ContinuousLinearMap.id ℝ ℝ)) excludes "compContinuousLinearMap"


-- Eliminate only a literal set-builder membership, retaining named predicate
-- notation and the actual membership instance.
#repair_render (fun x : ℝ => x ∈ Set.ofPred (fun y => 0 < y)) contains "0 < x"
#repair_render (fun x : ℝ => x ∈ Set.ofPred (fun y => 0 < y)) excludes r"\middle|"
@[tex_notation r"@x@\in W"] def NamedClass (x : ℝ) : Prop := 0 < x
#repair_render (fun x : ℝ => x ∈ Set.ofPred NamedClass) contains r"x\in W"
#repair_render (fun x : ℝ => x ∈ Set.ofPred NamedClass) excludes r"\middle|"
section
variable (custom : Membership ℝ (Set ℝ))
#repair_render (fun x : ℝ => @Membership.mem ℝ (Set ℝ) custom
  (Set.ofPred (fun y => 0 < y)) x) contains r"\middle|"
end


-- Full export also visits the unapplied function at the head of an
-- application. Scope recognizers must decline incomplete applications.
run_elab do
  let some scope ← LeanPrint.predicateScope.get | throwError "Missing scope hook"
  let bare ← mkConstWithFreshMVarLevels ``Filter.Eventually
  let result ← ((scope bare).run {}).run' {}
  unless result.isNone do throwError "Bare Eventually has no predicate scope"
  let e ← elabTerm (← `(term| ∀ z : ℝ, ∃ n ≥ (4 : ℕ), ∃ j : Fin 2,
    n ≤ n + 1 ∧ ∀ᶠ w in Filter.principal (Set.Icc z (z+1)), w ≤ z + n + j)) none
  synthesizeSyntheticMVarsNoPostponing
  withOptions (fun opts => opts.setBool `LeanPrint.compact false) do
    discard <| ((LeanPrint.expression (← instantiateMVars e)).run {}).run' {}
