import LeanPrint.Presentation
import LeanPrint.Export

open Lean Elab Command Term
open scoped ENNReal

-- Mathlib inserts ascriptions while elaborating overloaded constants. They do
-- not prove that an author wrote an annotation in this source file.
elab "#check_source_annotation " t:term " marked " expected:ident : command => do
  let printed ← liftTermElabM do
    let expr ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    let (json, _) ← ((LeanPrint.expression (← instantiateMVars expr)).run {}).run {}
    pure json.compress
  let marked := (printed.splitOn "typedTex").length > 1
  unless marked == (expected.getId == `yes) do
    throwError "Unexpected source annotation evidence: {printed}"

#check_source_annotation (∀ x : ENNReal, x < ∞) marked no
#check_source_annotation (∀ x : ENNReal, x < (∞ : ENNReal)) marked yes
#check_source_annotation (∀ s : Set ℝ, s = Set.univ) marked no
#check_source_annotation (∀ s : Set ℝ, s = (Set.univ : Set ℝ)) marked yes

-- A restriction written as command syntax retains its annotated endpoint all
-- the way through the bounded binder. Syntax quotation is generated syntax:
-- its textual appearance in a quotation is not a canonical source range.
#check_source_annotation (∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ x : ℝ, t < x) marked yes
run_elab do
  let e ← elabTerm (← `(term| ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ x : ℝ, t < x)) none
  synthesizeSyntheticMVarsNoPostponing
  let (json, _) ← ((LeanPrint.expression (← instantiateMVars e)).run {}).run {}
  if (json.compress.splitOn "typedTex").length > 1 then
    throwError "Generated quotation falsely acquired authored type provenance"
