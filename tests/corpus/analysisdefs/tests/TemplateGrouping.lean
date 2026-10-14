import LeanPrint.Mathematics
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




@[renders_as r"\exp(#1)"]
local notation "testExp(" x ")" => Real.exp x
#renders (fun (x y : ℝ) => testExp(x * y)) contains "\\exp(x \\cdot y)"
#renders (fun (x y : ℝ) => testExp(x * y)) excludes "\\exp(("
@[renders_as r"\sqrt{#1}"]
local notation "testRoot(" x ")" => Real.sqrt x
#renders (fun (x y : ℝ) => testRoot(x + y)) contains "\\sqrt{x + y}"
@[renders_as r"#1^{2}"]
local notation "testSquare(" x ")" => (x : ℝ)^2
#renders (fun (x y : ℝ) => testSquare(x + y)) contains "(x + y)^{2}"
