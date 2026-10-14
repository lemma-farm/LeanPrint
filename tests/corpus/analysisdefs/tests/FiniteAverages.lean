import LeanPrint.Series
import LeanPrint.AnalysisExtras
import LeanPrint.Export

open Lean Meta Elab Command Term
open scoped BigOperators ENNReal

elab "#average_renders " t:term " contains " needle:str : command => do
  let rendered ← liftTermElabM do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    LeanTeX.run_latexPP (← instantiateMVars e)
      { familySubscripts := false, allowShadowing := false }
  unless (rendered.splitOn needle.getString).length > 1 do
    throwError "Expected {needle.getString} in {rendered}"

elab "#average_renders " t:term " excludes " needle:str : command => do
  let rendered ← liftTermElabM do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    LeanTeX.run_latexPP (← instantiateMVars e)
      { familySubscripts := false, allowShadowing := false }
  if (rendered.splitOn needle.getString).length > 1 then
    throwError "Did not expect {needle.getString} in {rendered}"

-- Real, extended-real, explicit finite-set and native mathlib expectations.
#average_renders (fun (f : Fin 7 → ℝ) => (∑ i, f i) / Fintype.card (Fin 7))
  contains "\\PrintAverageSum"
#average_renders (fun (f : Fin 7 → ℝ) => (∑ i, f i) / Fintype.card (Fin 7))
  contains "i\\in [7]"
#average_renders (fun (s : Finset ℕ) (f : ℕ → ℝ) => (∑ i ∈ s, f i) / s.card)
  contains "\\PrintAverageSum"
#average_renders (fun (s : Finset ℕ) (f : ℕ → ℝ) => (∑ i ∈ s, f i) / s.card)
  contains "i\\in s"
#average_renders (fun (f : Fin 0 → ℝ) => (∑ i, f i) / Fintype.card (Fin 0))
  contains "\\PrintAverageSum"
#average_renders (fun (s : Finset ℕ) (f : ℕ → ℝ) => s.expect f)
  contains "\\PrintAverageSum"
#average_renders (fun (f : Fin 3 → ℝ≥0∞) (p : ℝ) =>
    ((∑ i, (f i).rpow p) / Fintype.card (Fin 3)).rpow (1 / (2 * p)))
  contains "\\PrintAverageSum"
#average_renders (fun (f : Fin 3 → ℝ≥0∞) (p : ℝ) =>
    ((∑ i, (f i).rpow p) / Fintype.card (Fin 3)).rpow (1 / (2 * p)))
  contains "^{p}"

-- Finite grids use Cartesian powers in both sums and averages. The exponent
-- counts coordinates; the base is the range of each zero-based coordinate.
#average_renders (fun (d k : ℕ) (f : (Fin d → Fin (3 ^ k)) → ℝ) =>
    (∑ j, f j) / Fintype.card (Fin d → Fin (3 ^ k)))
  contains "\\PrintAverageSum_{j\\in [3^{k}]^{d}}\\,"
#average_renders (fun (f : (Fin 2 → Fin 7) → ℝ) => ∑ j, f j)
  contains "\\sum_{j\\in [7]^{2}}\\,"
#average_renders (fun (f : (Fin 0 → Fin 0) → ℝ) =>
    (∑ j, f j) / Fintype.card (Fin 0 → Fin 0))
  contains "\\PrintAverageSum_{j\\in [0]^{0}}"
#average_renders (fun (s : Finset (Fin 2 → Fin 7)) (f : (Fin 2 → Fin 7) → ℝ) =>
    s.expect f)
  contains "\\PrintAverageSum_{i\\in s}"
#average_renders (fun (f : ((i : Fin 2) → Fin (i.val + 1)) → ℝ) => ∑ j, f j)
  contains "\\sum_{j\\in"

-- A norm needs no extra brackets; an additive summand still needs grouping.
#average_renders (fun (f : Fin 7 → ℝ) => (∑ i, ‖f i‖) / Fintype.card (Fin 7))
  contains "\\,\\lvert"
#average_renders (fun (f g : Fin 7 → ℝ) =>
    (∑ i, (f i + g i)) / Fintype.card (Fin 7))
  contains "\\,\\lbrack{}f(i) + g(i)\\rbrack{}"

-- Nonmatching domain, shifted cardinality, and floor division retain the quotient.
#average_renders (fun (s t : Finset ℕ) (f : ℕ → ℝ) => (∑ i ∈ s, f i) / t.card)
  excludes "\\PrintAverageSum"
#average_renders (fun (f : Fin 7 → ℝ) => (∑ i, f i) / Fintype.card (Fin 8))
  excludes "\\PrintAverageSum"
#average_renders (fun (f : Fin 7 → ℝ) => (∑ i, f i) / (Fintype.card (Fin 7) + 1))
  excludes "\\PrintAverageSum"
#average_renders (fun (f : Fin 7 → ℕ) => (∑ i, f i) / Fintype.card (Fin 7))
  excludes "\\PrintAverageSum"
