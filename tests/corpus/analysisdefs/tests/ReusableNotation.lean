import LeanPrint.Matrix
import LeanPrint.AnalysisExtras
import LeanPrint.Export
open Lean Meta Elab Command Term
elab "#renders " t:term " contains " needle:str : command => do
  let rendered ← liftTermElabM do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    LeanTeX.run_latexPP (← instantiateMVars e) { familySubscripts := false, allowShadowing := false }
  -- Invisible line breaks do not change the mathematical notation asserted here.
  let rendered := rendered.replace "\\allowbreak" ""
  unless (rendered.splitOn needle.getString).length > 1 do
    throwError "Expected {needle.getString} in {rendered}"

elab "#renders " t:term " excludes " needle:str : command => do
  let rendered ← liftTermElabM do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    LeanTeX.run_latexPP (← instantiateMVars e) { familySubscripts := false, allowShadowing := false }
  let rendered := rendered.replace "\\allowbreak" ""
  if (rendered.splitOn needle.getString).length > 1 then
    throwError "Did not expect {needle.getString} in {rendered}"



-- Generic scalar signals, finite matrices, and constrained optimization.
@[tex_name "T"] def signalValue (f : ℕ → ℝ) : ℝ := f 0
#renders (fun (f : ℕ → ℝ) => signalValue (fun n => (f n)⁻¹)) contains "\\cdot"
#renders (fun (f : ℕ → ℝ) => signalValue (fun n => ‖(f n)⁻¹‖)) contains "\\cdot"
#renders (fun (f : ℕ → ℝ) => signalValue (fun n => f n - f (n+1))) contains "\\mapsto"
#renders (fun (f : ℕ → ℝ) => signalValue (fun n => f n - f n)) excludes "\\cdot"
#renders (fun (f : ℕ → Matrix (Fin 2) (Fin 2) ℝ) => signalValue (fun n => Matrix.trace (f n))) contains "\\operatorname{tr}"
#renders (fun (f : ℕ → Matrix (Fin 2) (Fin 2) ℝ) => signalValue (fun n => Matrix.trace (f n))) contains "\\cdot"
#renders (fun (b : Fin 2 → Fin 3 → ℝ) => Matrix.of b) contains "i\\in [2]"
#renders (fun (b : Fin 2 → Fin 3 → ℝ) => Matrix.of b) contains "j\\in [3]"
#renders (fun (b : Fin 2 → Fin 3 → ℝ) => Matrix.of b) excludes "\\operatorname{Mat}"
#renders (fun (f : ℕ → ℝ) => ⨆ (n : ℕ) (_ : n ≤ 7), f n) contains "\\substack"
#renders (fun (f : ℕ → ℝ) => ⨆ (n : ℕ) (_ : n ≤ 7), f n) contains "n \\leq 7"
#renders (fun (f : ℕ → ℝ) => ⨅ n, ⨆ m, f n + f m) contains "\\sup"
#renders (fun (f : ℕ → ℝ) => ⨅ n, ⨆ m, f n + f m) contains "\\inf"

-- Source reformulations use pointwise instances, not renderer simplification.
example {X F : Type*} [Sub F] (f g : X → F) :
    (fun x => f x - g x) = f - g := rfl
example {X F : Type*} [Inv F] (f : X → F) :
    (fun x => (f x)⁻¹) = f⁻¹ := rfl
#renders (⨆ (n : ℕ) (h : n < 7), (⟨n, h⟩ : Fin 7).val) contains "h :"
#renders (fun (f : ℕ → ℝ) => ⨆ (n : ℕ) (_ : n ≤ 7) (_ : 2 ≤ n), f n) contains "2 \\leq n"
#renders (fun (b : Fin 2 → Fin 3 → ℝ) => Matrix.of b) contains "b(i, j)"

#renders (fun (a' : ℝ) => a'⁻¹) contains "{a'}^{-1}"

-- Positive-part casts use one precedence-aware pair of parentheses.
#renders (fun (a b : ℝ) => ENNReal.ofReal (a + b)) contains "(a + b)_{+}"
#renders (fun (a b : ℝ) => ENNReal.ofReal (a + b)) excludes "((a + b))"
#renders (fun (a : ℝ) => ENNReal.ofReal a) contains "(a)_{+}"
#renders (fun (μ ν : MeasureTheory.Measure ℝ) (f : ℝ × ℝ → ENNReal) =>
  MeasureTheory.lintegral (μ.prod ν) f) contains "\\mathrm d("
