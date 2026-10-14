import LeanPrint.Mathematics
import LeanPrint.Export

open Lean Meta Elab Command MeasureTheory

namespace LebesgueAliasTests

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Domain := Plane

noncomputable def normIntegral : ℝ :=
  ∫ x : Domain, ‖x‖ ∂(volume : Measure Domain)

noncomputable def measuredIntegral (μ : Measure Domain) : ℝ :=
  ∫ x : Domain, ‖x‖ ∂μ

elab "#check_lebesgue_aliases" : command => do
  liftTermElabM do
    let ci ← getConstInfo ``normIntegral
    let text ← LeanTeX.run_latexPP ci.value! {}
    unless (text.splitOn "\\mathrm dx").length > 1 do
      throwError "Explicitly typed Lebesgue measure was not recognized: {text}"
    if (text.splitOn "\\mathrm{vol}").length > 1 then
      throwError "Unnecessary named measure in Lebesgue integral: {text}"
    let ci ← getConstInfo ``measuredIntegral
    forallTelescope ci.type fun xs _ => do
      let text ← LeanTeX.run_latexPP (ci.value!.beta xs) {}
      unless (text.splitOn "\\mu").length > 1 do
        throwError "A general measure must remain visible: {text}"

#check_lebesgue_aliases

end LebesgueAliasTests
