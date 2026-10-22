import LeanPrint.Mathematics

open Lean Meta Elab Command Term
open scoped BigOperators

elab "#fin_display " t:term " contains " expected:str : command =>
  liftTermElabM do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let originalType ← inferType e
    let actual ← LeanTeX.run_latexPP e {}
    unless actual.contains expected.getString do
      throwError "Expected {expected.getString} in {actual}"
    unless (← inferType e) == originalType do
      throwError "Rendering changed the finite ordinal's type"

run_cmd liftTermElabM do
  for (size, expected) in #[(0, "\\varnothing"), (1, "\\{0\\}"),
      (2, "\\{0,\\ldots,1\\}"), (7, "\\{0,\\ldots,6\\}")] do
    let actual ← LeanTeX.run_latexPP (mkApp (mkConst ``Fin) (mkNatLit size)) {}
    unless actual == expected do
      throwError "Wrong finite ordinal: expected {expected}, got {actual}"

#fin_display (fun k : ℕ => Fin k) contains r"\{0,\ldots,k - 1\}"
#fin_display (fun k : ℕ => Fin (k + 1)) contains r"\{0,\ldots,(k + 1) - 1\}"
#fin_display (Fin (3 ^ 20)) contains r"\{0,\ldots,3^{20} - 1\}"
#fin_display (Fin (7 : ℕ)) contains r"{7}_{(\mathbb{N})} - 1"
#fin_display (fun (f : (Fin 2 → Fin 7) → ℝ) => ∑ i, f i)
  contains r"i\in \{0,\ldots,6\}^{2}"
#fin_display (fun (f : (Fin 0 → Fin 0) → ℝ) => ∑ i, f i)
  contains r"i\in \varnothing^{0}"

section
-- A source-local abbreviation must remain local, including finite powers.
attribute [local tex_notation r"[@n@]"] Fin
#fin_display (Fin 7) contains "[7]"
#fin_display (fun (f : (Fin 2 → Fin 7) → ℝ) => ∑ i, f i)
  contains r"i\in [7]^{2}"
end

#fin_display (Fin 7) contains r"\{0,\ldots,6\}"
