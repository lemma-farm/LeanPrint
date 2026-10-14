import LeanPrint.Presentation
import LeanPrint.Export

open Lean Meta Elab Command Term

private partial def strings : Json → String
  | .str s => s
  | .arr xs => String.intercalate "\n" (xs.toList.map strings)
  | .obj xs => String.intercalate "\n" (xs.toList.map (strings ∘ Prod.snd))
  | _ => ""

structure Envelope (P : ℕ → ℝ → ℝ) (s : Set ℝ) where
  lower : ∀ n x, x ∈ s → 0 ≤ P n x
  upper : ∀ k y, y ∈ s → P k y ≤ 1

structure DifferentDomains (P : ℝ → ℝ) (s t : Set ℝ) where
  lower : ∀ x, x ∈ s → 0 ≤ P x
  upper : ∀ y, y ∈ t → P y ≤ 1

structure DifferentDocs (P : ℝ → ℝ) where
  /-- First assertion. -/
  lower : ∀ x, 0 ≤ P x
  /-- A separately documented assertion. -/
  upper : ∀ y, P y ≤ 1

structure DifferentInstances (α : Type) (r s : LE α) (a c : α) where
  lower : ∀ b, @LE.le α r a b
  upper : ∀ b, @LE.le α s b c

run_elab do
  for compact in [false, true] do
    withOptions (fun opts => opts.setBool `LeanPrint.compact compact) do
      let j ← ((LeanPrint.declaration ``Envelope).run {}).run' {}
      let raw := (j.getObjValAs? (Array Json) "fields").toOption.getD #[]
      let shown := (j.getObjValAs? (Array Json) "fieldPresentation").toOption.getD #[]
      unless raw.size == 2 && shown.size == 1 do throwError "Lost source fields or grouping: {j}"
      let sources := (shown[0]!.getObjValAs? (Array Json) "sources").toOption.getD #[]
      unless sources == raw do throwError "Grouped field provenance differs from raw fields"
      let txt := strings ((shown[0]!.getObjVal? "type").toOption.getD Json.null)
      unless (txt.splitOn "0 \\leq P(").length > 1 &&
          (txt.splitOn ") \\leq 1").length > 1 do
        throwError "Missing quantified inequality chain: {txt}"
      for name in [``DifferentDomains, ``DifferentDocs, ``DifferentInstances] do
        let j ← ((LeanPrint.declaration name).run {}).run' {}
        if (j.getObjVal? "fieldPresentation").isOk then
          throwError "Unsafe grouping for {name}: {j}"

-- The actual theorem-hypothesis path shares the same checked grouping. The
-- logical view marks a grouped proposition as an assumption, never a variable.
run_elab do
  let e ← elabTerm (← `(term| ∀ (P : ℕ → ℝ → ℝ) (s : Set ℝ),
    (∀ n x, x ∈ s → 0 ≤ P n x) → (∀ k y, y ∈ s → P k y ≤ 1) → True)) none
  synthesizeSyntheticMVarsNoPostponing
  let j ← ((LeanPrint.expression (← instantiateMVars e)).run {}).run' {}
  let tree := LeanPrint.Document.logicalTree j
  let txt := strings tree
  unless (txt.splitOn "0 \\leq P(").length > 1 &&
          (txt.splitOn ") \\leq 1").length > 1 do
    throwError "Hypotheses were not chained: {tree}"
  let scope := (tree.getObjVal? "body").toOption.getD Json.null
  unless (scope.getObjValAs? String "label").toOption == some "If" &&
      (scope.getObjValAs? Bool "assumptions").toOption == some true do
    throwError "Grouped propositions became quantified data: {tree}"


run_elab do
  let e ← elabTerm (← `(term| (∀ x : ℝ, 0 ≤ x) → (∀ y : ℝ, y ≤ 1) → (2 : ℝ) = 2)) none
  synthesizeSyntheticMVarsNoPostponing
  let j ← ((LeanPrint.expression (← instantiateMVars e)).run {}).run' {}
  let tree := LeanPrint.Document.logicalTree j
  let bindings := (tree.getObjValAs? (Array Json) "bindings").toOption.getD #[]
  unless bindings.size == 1 do throwError "Expected one grouped assumption: {tree}"
  let p := (bindings[0]!.getObjVal? "type").toOption.getD Json.null
  let logical := (p.getObjVal? "logical").toOption.getD Json.null
  unless (logical.getObjValAs? String "kind").toOption == some "scope" &&
      ((strings logical).splitOn "\\leq").length > 2 do
    throwError "Assumption consumer was not given its scoped condition: {tree}"

run_elab do
  let e ← elabTerm (← `(term| (∀ x : ℝ, 0 < x → ∃ δ : ℝ, δ > 0 ∧ x < δ) → True)) none
  synthesizeSyntheticMVarsNoPostponing
  let j ← ((LeanPrint.expression (← instantiateMVars e)).run {}).run' {}
  let tree := LeanPrint.Document.logicalTree j
  let bindings := (tree.getObjValAs? (Array Json) "bindings").toOption.getD #[]
  let p := (bindings[0]!.getObjVal? "type").toOption.getD Json.null
  let logical := (p.getObjVal? "logical").toOption.getD Json.null
  unless (logical.getObjValAs? String "kind").toOption == some "scope" &&
      ((strings logical).splitOn "There exists").length > 1 do
    throwError "Nested quantified assumption lost its canonical tree: {tree}"
