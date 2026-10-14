import Math
import LeanPrint.Export
import AnalysisDefsTargets.KdV

open AnalysisDefsTargets.KdV

-- Select imported declarations without mutating their declaration-owned attributes.
-- This is presentation metadata only; every formula is exported from Lean's environment.
open Lean Elab Command in
run_elab do
  let declarations : Array (Name × String × String) := #[
    (`AnalysisDefsTargets.KdV.KdVData, "Certified weak spatial differential", "Solution data and energy regularity"),
    (`AnalysisDefsTargets.KdV.HasH1Regularity, "Continuous H¹ trajectories", "Solution data and energy regularity"),
    (`AnalysisDefsTargets.KdV.SolvesDistributionalKdV, "The distributional KdV equation", "Solution data and energy regularity"),
    (`AnalysisDefsTargets.KdV.H1Solution, "Global H¹ solutions", "Solution data and energy regularity"),
    (`AnalysisDefsTargets.KdV.solitonProfile, "The soliton profile", "Solitons and non-dispersion"),
    (`AnalysisDefsTargets.KdV.solitonSum, "A travelling soliton sum", "Solitons and non-dispersion"),
    (`AnalysisDefsTargets.KdV.IsMultiSolitonAt, "Multi-soliton asymptotics", "Solitons and non-dispersion"),
    (`AnalysisDefsTargets.KdV.leftTailNonDispersion, "Uniform left-tail localization", "Solitons and non-dispersion"),
    (`AnalysisDefsTargets.KdV.nonDispersiveSchwartzSolutionsAreMultiSolitons,
      "Theorem 1.8 · Non-dispersive KdV solutions are multi-solitons", "Friederich’s rigidity theorem")]
  for (name, title, sectionTitle) in declarations do
    modifyEnv fun env => LeanPrint.entries.addEntry env {
      name, title, sectionTitle,
      notations := LeanPrint.notationRules.getState env,
      overrides := LeanPrint.presentationOverrides.getState env }

#export_document pretty "output/pdf/kdv-targets.json" title "Non-dispersive KdV solutions are multi-solitons"
