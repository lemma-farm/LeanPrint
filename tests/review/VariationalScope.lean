import LeanPrint.Presentation

open Lean Elab Command Term
open scoped ENNReal

-- The whole sum is the objective of the infimum, including its second term.
-- This is the same binding shape used by the a.e. Hölder norm.
run_cmd liftTermElabM do
  let e ← elabTerm (← `(⨅ (x : ℝ≥0∞) (_ : 0 < x), x + x)) none
  synthesizeSyntheticMVarsNoPostponing
  let text ← LeanTeX.run_latexPP (← instantiateMVars e) {}
  unless text.contains "\\inf\\quad \\bigl[" &&
      text.contains "+" && text.contains "\\bigr]\\\\[5pt]" do
    throwError "A variational sum lost its operand delimiters: {text}"

-- Metric operations must use the mathematical binder printer, including
-- renamed bound variables, rather than a raw Lean term inside mathematics.
run_cmd liftTermElabM do
  let e ← elabTerm (← `(fun (x : ℝ) => edist x x)) none
  synthesizeSyntheticMVarsNoPostponing
  let text ← LeanTeX.run_latexPP (← instantiateMVars e) {}
  unless text.contains "d_{\\mathrm{ext}}" && !text.contains "edist " do
    throwError "Extended distance fell back to a Lean application: {text}"
