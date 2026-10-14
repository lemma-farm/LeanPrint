import LeanPrint.Matrix
import LeanPrint.AnalysisExtras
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




-- A subscript and a bare occurrence of the same operand need different grouping.
@[tex_notation r"Q_{@r@}"] def indexedQuantity (r : ℝ) : ℝ := r
@[tex_notation r"Q_{@r@}+@r@"] def repeatedQuantity (r : ℝ) : ℝ := r
@[tex_name "T"] def scalarFieldValue (f : ℕ → ℝ) : ℝ := f 0
@[tex_name "S"] def matrixFieldValue (f : ℕ → Matrix (Fin 2) (Fin 2) ℝ) : ℝ := (f 0) 0 0

#renders (indexedQuantity (5 / 8)) contains "Q_{5 / 8}"
#renders (indexedQuantity (5 / 8)) excludes "\\left"
#renders (1 / indexedQuantity (5 / 8)) excludes "\\tfrac"
#renders (fun (a b : ℝ) => repeatedQuantity (a + b)) contains "Q_{a + b}+(a + b)"
#renders (fun (a b c : ℝ) => a / (b / c)) excludes "\\tfrac"
#renders (1 : Matrix (Fin 2) (Fin 2) ℝ) contains "I_{2}"
#renders (1 : ℝ) excludes "I_"
#renders (fun (f : ℕ → ℝ) => matrixFieldValue (fun n => f n • (1 : Matrix (Fin 2) (Fin 2) ℝ))) contains "f(\\cdot)"
#renders (fun (f : ℕ → ℝ) => matrixFieldValue (fun n => f n • (1 : Matrix (Fin 2) (Fin 2) ℝ))) contains "I_{2}"
#renders (fun (f : ℕ → ℝ) => matrixFieldValue (fun n => (f n • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹)) contains "\\cdot"
#renders (fun (f : ℕ → ℝ) => scalarFieldValue (fun n => (2 : ℝ) • f n)) contains "\\cdot"
#renders (fun (f g : ℕ → ℝ) => scalarFieldValue (fun n => f n • g n)) excludes "f(\\cdot)"
#renders (fun (f : ℕ → ℝ) => scalarFieldValue (fun n => f n • f n)) excludes "f(\\cdot)"
#renders (Set.Ico (0 : ℝ) 1) contains "[0,1)"
#renders (Set.Icc (0 : ℝ) 1) contains "[0,1]"

@[tex_notation r"F(@r@)"] def enclosedQuantity (r : ℝ) : ℝ := r
#renders (fun (a b : ℝ) => enclosedQuantity (a + b)) contains "F(a + b)"
#renders (fun (a b : ℝ) => enclosedQuantity (a + b)) excludes "F(("
#renders (fun (a b c : ℝ) => (a / b) ^ c) contains "\\left(\\frac"
#renders (fun (a b c d : ℝ) => indexedQuantity ((a + b) / (c + d))) contains "Q_{(a + b) / (c + d)}"


-- Chain grouping preserves every source term and never merges by spelling.
elab "#sequence " t:term " groups " count:num " sources " sourceCount:num : command => do
  liftTermElabM do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    forallTelescope e fun _ body => do
      let some printer ← LeanPrint.sequencePresentation.get | throwError "Missing sequence printer"
      let groups ← ((printer body).run {}).run' {}
      let actual := groups.map Array.size |>.getD 0
      unless actual == count.getNat do
        throwError "Expected {count.getNat} groups, got {actual}"
      if let some groups := groups then
        let total := groups.foldl (fun n g => n + g.sources.size) 0
        unless total == sourceCount.getNat do
          throwError "Expected {sourceCount.getNat} source terms, got {total}"

#sequence (∀ a b c d : ℝ, a ≤ b ∧ b ≤ c ∧ c ≤ d) groups 1 sources 3
#sequence (∀ a b c d : ℝ, a ≤ b ∧ b ≤ c ∧ d ≤ a ∧ a ≤ b) groups 2 sources 4
#sequence (∀ a b c : ℝ, a ≤ b ∧ b < c) groups 1 sources 2
#sequence (∀ a b c d : ℝ, a < b ∧ b ≤ c ∧ c < d) groups 1 sources 3
#sequence (∀ a b c : ℝ, b ≥ a ∧ c > b) groups 1 sources 2
#sequence (∀ a b c d : ℝ, a ≤ b ∧ c ≤ d) groups 0 sources 0
#sequence (∀ a b c : ℝ, a < b ∧ b < c ∧ True) groups 2 sources 3


-- The exporter also visits partially applied connective heads.
-- Equal-looking glyphs with different underlying relations must not be joined.
private abbrev reverseLE : LE ℝ := ⟨fun x y => y ≤ x⟩
private abbrev reverseLT : LT ℝ := ⟨fun x y => y < x⟩
#sequence (∀ a b c : ℝ, a ≤ b ∧ @LE.le ℝ reverseLE b c) groups 0 sources 0
#sequence (∀ a b c : ℝ, a ≤ b ∧ @LT.lt ℝ reverseLT b c) groups 0 sources 0

#sequence And groups 0 sources 0
#sequence (And True) groups 0 sources 0


-- Explicit matrix identity types retain the coefficient field without
-- redundantly attaching the entire square-matrix type to I_n.
#renders (1 : Matrix (Fin 2) (Fin 2) ℝ) contains "I_{2}(\\mathbb R)"
#renders (1 : Matrix (Fin 2) (Fin 2) ℝ) excludes "\\times"
#renders (1 : Matrix (Fin 3) (Fin 3) ℕ) contains "I_{3}(\\mathbb{N})"
#renders (1 : ℝ) excludes "I_"
