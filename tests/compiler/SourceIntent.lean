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
