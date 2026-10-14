import LeanPrint.Mathematics
import LeanPrint.Export
open Lean Meta Elab Command Term

elab "#application " t:term " contains " yes:str " excludes " no:str : command => do
  let rendered ← liftTermElabM do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    LeanTeX.run_latexPP (← instantiateMVars e)
      { familySubscripts := false, allowShadowing := false }
  unless (rendered.splitOn yes.getString).length > 1 do
    throwError "Expected {yes.getString} in {rendered}"
  if (rendered.splitOn no.getString).length > 1 then
    throwError "Did not expect {no.getString} in {rendered}"

@[tex_name "F"] def scalarFamily (a b c : ℝ) : ℝ := a + b + c
#application (fun (x y z : ℝ) => scalarFamily x y z)
  contains "F(x,\\allowbreak y,\\allowbreak z)" excludes "F\\Bigl"
#application (fun (x y z : ℝ) => scalarFamily x (y / z) z)
  contains "\\Bigl(x,\\allowbreak \\frac{y}{z},\\allowbreak z\\Bigr)" excludes "F\\left"

structure Coefficients where
  coeff : ℕ → ℝ
@[tex_name "G"] def coefficients (a b : ℝ) : Coefficients := ⟨fun _ => a + b⟩
#application (fun (a b : ℝ) (n : ℕ) => (coefficients a b).coeff n)
  contains "\\mathit{coeff}(G(a,\\allowbreak b))(n)" excludes "\\mathit{coeff}_{G"
#application (fun (c : Coefficients) (n : ℕ) => c.coeff n)
  contains "\\mathit{coeff}_{c}(n)" excludes "\\mathit{coeff}(c)"
