import LeanPrint.Series
import LeanPrint.Matrix
import LeanPrint.Export
open Lean Meta Elab Command Term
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




-- Unrelated optimization problems exercise the general constrained layout.
#renders (fun (f : ℕ → ℝ) => ⨅ (n : ℕ) (_ : n ≤ 7), f n) contains "\\text{over }n"
#renders (fun (f : ℕ → ℝ) => ⨅ (n : ℕ) (_ : n ≤ 7), f n) contains "\\text{subject to }"
#renders (fun (f : ℕ → ℝ) => ⨆ (n : ℕ) (_ : n ≤ 7), f n) contains "\\sup"
#renders (fun (f : ℕ → ℝ) => ⨅ (n : ℕ) (_ : n ≤ 7), f n) excludes "\\substack"
#renders (fun (f : ℕ → ℝ) => ⨅ (n : ℕ) (_ : n ≤ 7), (f n + 1)^2) contains "\\begin{aligned}&"
#renders (fun (f : ℕ → ℝ) => ⨅ (n : ℕ) (_ : n ≤ 7), (f n + 1)^2) contains "^{2}"
#renders (⨆ (n : ℕ) (h : n < 7), (⟨n, h⟩ : Fin 7).val) contains "h:"
#renders (fun (f : ℕ → ℝ) => ⨅ (n : ℕ) (_ : n ≤ 7), ⨆ m, f n + f m) contains "\\sup"
#renders (fun (f : ℕ → ℝ) => ⨅ (n : ℕ) (_ : n ≤ 7), ⨆ m, f n + f m) contains "\\inf"
#renders (fun (f : ℕ → ℝ) => ⨅ n, f n) excludes "\\text{over }"
