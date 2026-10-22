import LeanPrint.Presentation

/-! Standard vocabulary found missing by independent mathematical reading reviews.
These checks include negative controls for infinite measures and non-matrix ones. -/
open Lean Meta Elab Command Term
open MeasureTheory
open scoped ENNReal NNReal

elab "#vocabulary " t:term " contains " needle:str : command => do
  let rendered ← liftTermElabM do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    let printed ← LeanTeX.runLatexPP (← instantiateMVars e)
      {familySubscripts := false, allowShadowing := false}
    if printed.render.1.hasFallback then throwError "Vocabulary fallback: {printed.render.1.plain}"
    pure printed.render.1.plain
  unless rendered.contains needle.getString do
    throwError "Expected {needle.getString} in {rendered}"

elab "#vocabulary " t:term " excludes " needle:str : command => do
  let rendered ← liftTermElabM do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    let printed ← LeanTeX.runLatexPP (← instantiateMVars e)
      {familySubscripts := false, allowShadowing := false}
    if printed.render.1.hasFallback then throwError "Vocabulary fallback: {printed.render.1.plain}"
    pure printed.render.1.plain
  if rendered.contains needle.getString then
    throwError "Did not expect {needle.getString} in {rendered}"

#vocabulary (fun (s : Finset ℕ) => s.card) contains "\\lvert"
#vocabulary (fun (s : Finset ℕ) => (s.card : ℝ) ^ (1 / 2 : ℝ)) contains "\\lvert"
#vocabulary (fun (s : Finset ℕ) => s.Nonempty) contains "\\ne\\varnothing"
#vocabulary (fun (n : ℕ) => Even n) contains "is even"
#vocabulary (fun (b x : ℝ) => Real.logb b x) contains "\\log"
#vocabulary (fun (x : ℝ) => Int.ceil x) contains "\\lceil"
#vocabulary (fun (s : Set ℕ) (h : s.Finite) => h.toFinset.card) contains "\\lvert"
#vocabulary (fun (s t : Set ℕ) => s \ t) contains "\\setminus"
#vocabulary (fun (s t : Finset ℕ) => s \ t) contains "\\setminus"
#vocabulary (fun (s : Set ℕ) (f : ℕ → Set ℝ) => s.PairwiseDisjoint f)
  contains "are pairwise disjoint"
#vocabulary (fun (P : Measure ℝ) => IsProbabilityMeasure P) contains "is a probability measure"
#vocabulary (fun (P : Measure ℝ) (s : Set ℝ) => P.real s) contains "toReal"
#vocabulary (fun (P : Measure ℝ) (_ : IsProbabilityMeasure P) (s : Set ℝ) => P.real s)
  excludes "toReal"
#vocabulary (fun (P : Measure ℝ) (_ : IsFiniteMeasure P) (s : Set ℝ) => P.real s)
  excludes "toReal"
-- A finite-value witness also suffices without a globally finite measure.
#vocabulary (fun (P : Measure ℝ) (s : Set ℝ) (_ : P s < ⊤) => P.real s)
  excludes "toReal"
#vocabulary ((⊤ : Measure ℝ).real Set.univ) contains "toReal"

-- Averages use the integral's domain, differential and scoping rules.
#vocabulary (fun (f : ℝ → ℝ) => ⨍ x, f x) contains "\\fint"
#vocabulary (fun (μ : Measure ℝ) (s : Set ℝ) (f : ℝ → ℝ) => ⨍ x in s, f x ∂μ)
  contains "\\fint_{s}"
#vocabulary (fun (μ : Measure ℝ) (s : Set ℝ) (f : ℝ → ℝ) => ⨍ x in s, f x ∂μ)
  contains "\\mathrm d\\mu"
#vocabulary (fun (μ : Measure ℝ) (s : Set ℝ) (f : ℝ → ℝ) =>
    (⨍ x in s, f x ∂μ) ^ 2) contains "^{2}"
#vocabulary (fun (f : ℝ → ℝ) => ∫ x, f x) excludes "\\fint"

-- Honest inclusions retain infinity; conversion back to reals is different.
#vocabulary (fun (C : ℝ≥0) (x : ℝ≥0∞) =>
    EReal.exp (C * (x ^ (1 / 2 : ℝ)).toEReal)) contains "e^{"
#vocabulary (fun (C : ℝ≥0) (x : ℝ≥0∞) =>
    EReal.exp (C * (x ^ (1 / 2 : ℝ)).toEReal)) excludes "toEReal"
#vocabulary (⊤ : ℝ≥0∞).toEReal contains "\\infty"
#vocabulary (fun (x : EReal) => x.toReal) contains "toReal"

abbrev SquareArray (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev NestedSquareArray (n : ℕ) := SquareArray n
#vocabulary (1 : NestedSquareArray 3) contains "I"
#vocabulary (1 : ℝ) excludes "I"
#vocabulary (1 : (Fin 3 → Fin 3 → ℝ)) excludes "I"
