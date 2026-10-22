import LeanPrint.Presentation

open Lean LeanTeX Elab Command Term

namespace SetDelimiterAlignment

-- A closed set with several conditions exercises the escaped, scalable braces
-- beneath an overline, where top alignment would almost double their height.
run_cmd liftTermElabM do
  let e ← elabTerm (← `(closure {x : ℝ | 0 < x ∧ x ≤ 1})) none
  synthesizeSyntheticMVarsNoPostponing
  let text ← LeanTeX.run_latexPP (← instantiateMVars e) {}
  unless text.contains "\\overline{\\left\\{\\begin{aligned}&" &&
      text.contains "\\land" && !text.contains "\\begin{aligned}[t]" do
    throwError "A stacked closed set lost its centered delimiter interior: {text}"

-- A single condition still shares its row with the element and separator.
run_cmd liftTermElabM do
  let e ← elabTerm (← `({x : ℝ | 0 < x})) none
  synthesizeSyntheticMVarsNoPostponing
  let text ← LeanTeX.run_latexPP (← instantiateMVars e) {}
  unless text.contains "\\left\\{" && text.contains "\\middle|" &&
      !text.contains "\\begin{aligned}" do
    throwError "A one-condition set gained an unnecessary stacked layout: {text}"

private def references : Tex → Array SemanticReference
  | .text _ | .fallback .. => #[]
  | .append left right => references left ++ references right
  | .reference target body => #[target] ++ references body

-- Delimiter layout composes the original operands, including their ownership.
run_cmd do
  let target : SemanticReference := { identity := .constant ``Nat.succ, occurrence := 7 }
  let condition := Tex.reference target (.fallback "source bound" "\\frac{1}{2}")
  let rendered := MathPresentation.setComprehensionTex "x" condition true
  unless references rendered == #[target] && rendered.fallbackSources == #["source bound"] do
    throwError "Set delimiter layout lost typed operand provenance"

end SetDelimiterAlignment
