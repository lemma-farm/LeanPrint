import LeanPrint.Presentation

open Lean Elab Command Term
open scoped ENNReal

private def localTargets : LeanTeX.Tex → Array FVarId
  | .text _ | .fallback .. => #[]
  | .append left right => localTargets left ++ localTargets right
  | .reference ref body =>
    match ref.identity with
    | .local id => #[id] ++ localTargets body
    | _ => localTargets body

-- The variable's domain belongs before the bar when it is itself the objective.
run_cmd liftTermElabM do
  let e ← elabTerm (← `(⨆ (x : ℝ≥0∞) (_ : 0 < x), x)) none
  synthesizeSyntheticMVarsNoPostponing
  let text ← LeanTeX.run_latexPP (← instantiateMVars e) {}
  unless text.contains "\\sup\\left\\{x\\in [0,\\infty]\\;\\middle|" do
    throwError "The domain of an extremal variable was not attached to it: {text}"

-- Identical typography is not evidence that the objective is the bound variable.
@[tex_notation r"@x@"]
opaque sameTypography (x : ℝ≥0∞) : ℝ≥0∞ := x + x

run_cmd liftTermElabM do
  let e ← elabTerm (← `(⨅ (x : ℝ≥0∞) (_ : 0 < x), sameTypography x)) none
  synthesizeSyntheticMVarsNoPostponing
  let text ← LeanTeX.run_latexPP (← instantiateMVars e) {}
  unless text.contains "\\inf\\left\\{x\\;\\middle|\\;x\\in" do
    throwError "A distinct objective was mistaken for its printed variable: {text}"

-- The whole sum is the objective of the infimum, including its second term.
-- This is the same binding shape used by the a.e. Hölder norm.
run_cmd liftTermElabM do
  let e ← elabTerm (← `(⨅ (x : ℝ≥0∞) (_ : 0 < x), x + x)) none
  synthesizeSyntheticMVarsNoPostponing
  let text ← LeanTeX.run_latexPP (← instantiateMVars e) {}
  unless text.contains "\\inf\\left\\{\\bigl[" &&
      text.contains "+" && text.contains "\\bigr]\\;\\middle|" do
    throwError "A variational sum lost its operand delimiters: {text}"

-- Metric operations must use the mathematical binder printer, including
-- renamed bound variables, rather than a raw Lean term inside mathematics.
run_cmd liftTermElabM do
  let e ← elabTerm (← `(fun (x : ℝ) => edist x x)) none
  synthesizeSyntheticMVarsNoPostponing
  let text ← LeanTeX.run_latexPP (← instantiateMVars e) {}
  unless text.contains "d_{\\mathrm{ext}}" && !text.contains "edist " do
    throwError "Extended distance fell back to a Lean application: {text}"

-- A longer dependent telescope remains ordered and multiline, without added
-- point-sized row gaps. Changing infimum to supremum uses the same layout.
run_cmd liftTermElabM do
  let e ← elabTerm (← `(⨆ (x : ℝ≥0∞) (_ : 0 < x) (y : ℝ≥0∞), x + y)) none
  synthesizeSyntheticMVarsNoPostponing
  let text ← LeanTeX.run_latexPP (← instantiateMVars e) {}
  unless text.contains "\\begin{aligned}[t]&\\sup" &&
      text.contains "\\text{over }x" && text.contains "\\text{subject to }0" &&
      text.contains "\\text{over }y" && !text.contains "pt]" do
    throwError "Long variational telescope lost its multiline layout: {text}"

-- Proof-valued indices that the objective actually uses must remain named.
opaque proofObjective (x : ℝ≥0∞) (h : 0 < x) : ℝ≥0∞ := x

open LeanTeX LeanPrint in
latex_pp_app_rules (const := proofObjective)
  | _, #[x, h] => return atomTex tex!"F({← textOf x},{← textOf h})"

run_cmd liftTermElabM do
  let e ← elabTerm (← `(⨅ (x : ℝ≥0∞) (h : 0 < x), proofObjective x h)) none
  synthesizeSyntheticMVarsNoPostponing
  let printed ← withOptions (·.setBool `LeanTeX.navigation true) <|
    LeanTeX.runLatexPP (← instantiateMVars e)
  let text := printed.render.1.plain
  unless text.contains "h:" && text.contains "F(x,h)" do
    throwError "A proof-dependent objective lost its named constraint: {text}"
  let targets := localTargets printed.render.1
  let ids := targets.toList.eraseDups
  unless ids.length == 2 && ids.all (fun id => (targets.filter (· == id)).size ≥ 2) do
    throwError "Binder introductions and objective uses lost their shared local identities"

-- Mixed extrema must not be merged into one telescope.
run_cmd liftTermElabM do
  let e ← elabTerm (← `(⨅ (x : ℝ≥0∞) (_ : 0 < x), ⨆ y : ℝ≥0∞, x + y)) none
  synthesizeSyntheticMVarsNoPostponing
  let text ← LeanTeX.run_latexPP (← instantiateMVars e) {}
  unless text.contains "\\inf" && text.contains "\\sup" do
    throwError "Mixed extrema were flattened: {text}"

-- A tall objective still receives the multiline optimization layout.
run_cmd liftTermElabM do
  let e ← elabTerm (← `(⨅ (x : ℝ≥0∞) (_ : 0 < x), (x + x) ^ (2 : ℕ))) none
  synthesizeSyntheticMVarsNoPostponing
  let text ← LeanTeX.run_latexPP (← instantiateMVars e) {}
  unless text.contains "\\begin{aligned}[t]&\\inf" &&
      text.contains "\\left(\\begin{aligned}" && !text.contains "pt]" do
    throwError "A powered-sum objective lost its grouped multiline layout: {text}"
