import LeanPrint.AnalysisPresentation
import LeanPrint.Export
import AnalysisDefsTargets.CoarseDeGiorgi

open Lean Meta Elab Command Term
set_option LeanPrint.compact true

elab "#natural " t:term " contains " expected:str : command => do
  let result ← liftTermElabM do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    let j ← ((LeanPrint.expression (← instantiateMVars e)).run {}).run' {}
    return (LeanPrint.Document.logicalTree j).compress
  unless (result.splitOn expected.getString).length > 1 do
    throwError "Missing {expected.getString} in {result}"

#natural (∀ (N m n : ℕ), N ≤ m → N ≤ n → m + n ≥ N) contains "m,n"
#natural (∀ (ρ R : ℝ), 1/2 ≤ ρ → ρ < R → R ≤ 1 → ρ ≤ R)
  contains "with"
#natural (∀ (x : ℝ), x > 0 → x ≤ 2 → x < 3) contains "leq 2"
#natural (∀ (K : Set ℝ), IsCompact K → K ⊆ Set.Icc 0 1 → K.Nonempty)
  contains "compact"
#natural (∀ (u G : ℝ), (u,G) ∈ ({p : ℝ × ℝ | p.1 = p.2}) → u = G)
  contains "(u, G)"
#natural (∃ C : ℝ, ∀ x : ℝ, x ≤ C) contains "such that"
#natural (∃ C : ℝ, C = 0) contains "There exists"
#natural (∃ y : ℝ, y + 1 = 0 ∧ y ≤ 1) contains "such that the following hold"
#natural (∀ x : ℝ, x = 0 ∧ x ≤ 1) contains "The following hold"
-- Never turn a conclusion into a restriction.
#natural (∀ x : ℝ, 0 ≤ x) contains "formula"
-- Quantifier alternation must remain intact.
#natural (∀ x : ℝ, ∃ y : ℝ, y > x) contains "There exists"

-- The source still exposes every proof binder even when the presentation groups it.
run_elab do
  let t ← `(term| ∀ (N m n : ℕ), N ≤ m → N ≤ n → m + n ≥ N)
  let e ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let j ← ((LeanPrint.expression (← instantiateMVars e)).run {}).run' {}
  let rec count (j : Json) : Nat :=
    if (j.getObjValAs? String "kind").toOption == some "forall" then
      1 + count ((j.getObjVal? "body").toOption.getD Json.null)
    else 0
  unless count j == 5 do throwError "Lost source binders"

elab "#pretty " t:term " contains " expected:str : command => do
  let result ← liftTermElabM do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    LeanTeX.run_latexPP (← instantiateMVars e) {}
  unless (result.splitOn expected.getString).length > 1 do
    throwError "Missing {expected.getString} in {result}"

#pretty (fun (f : ℝ → ℝ) => ContDiffOn ℝ (⊤ : ℕ∞) f Set.univ) contains "infty"
#pretty (fun (f : ℝ → ℝ) => ContDiffOn ℝ ⊤ f Set.univ) contains "omega"
#pretty (fun x : ℝ => ‖x‖) contains "lvert"
#pretty (fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖) contains "lVert"
#pretty (fun x : ℝ => Real.exp x) contains "e^{x}"
#pretty (ENNReal.ofReal (-1 : ℝ)) contains "_{+}"
-- Truncating natural arithmetic is not disguised as field arithmetic.
#pretty (fun n : ℕ => ((n / 2 : ℕ) : ℝ)) contains "mathbb{N}"

-- Positivity simplification must fail safely for an unconstrained real.
run_elab do
  withLocalDeclD `x (mkConst ``Real) fun x => do
    if ← MathPresentation.nonnegativeConversion x then
      throwError "Unconstrained real incorrectly certified nonnegative"

-- This would fail if an untyped analytic top accidentally returned to the core.
example {d : ℕ} {a : AnalysisDefs.Space d → Matrix (Fin d) (Fin d) ℝ}
    {V : Set (AnalysisDefs.Space d)} {φ : AnalysisDefs.Space d → ℝ}
    (h : AnalysisDefsTargets.CoarseDeGiorgi.IsWeightedSmoothCore a V φ) :
    ContDiffOn ℝ (⊤ : ℕ∞) φ V := h.smooth
