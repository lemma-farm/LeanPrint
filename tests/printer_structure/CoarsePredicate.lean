import AnalysisDefsTargets.CoarseDeGiorgi
import AnalysisDefsTargets.CoarseDeGiorgiMathlib

open Lean Meta Elab Command LeanTeX

/-- Print the actual compiled source definition with the current profile,
without altering its selected-document snapshot or rebuilding its dependencies. -/
elab "#coarse_predicate " declaration:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo declaration
  let printed ← liftTermElabM do
    let info ← getConstInfoDefn name
    lambdaTelescope info.value fun _ body =>
      withOptions (·.setBool `LeanTeX.navigation true) <| runLatexPP body
  let tex := printed.render.1.plain
  for needle in ["\\bigm|", "\\forall", "\\implies", "\\land", "\\int", "is integrable"] do
    unless (tex.splitOn needle).length > 1 do
      throwError "Missing scoped condition {needle} in {name}: {tex}"
  if name.getString! == "weightedSubsolutions" then
    unless (tex.splitOn "\\implies").length == 3 do
      throwError "Subsolution must retain both nested implication scopes: {tex}"
  else
    unless (tex.splitOn "\\implies").length == 2 do
      throwError "Solution must retain its test-function implication: {tex}"
  let output := "output/acceptance/" ++ name.toString.replace "." "-" ++ "-predicate.tex"
  liftIO <| IO.FS.writeFile output tex

#coarse_predicate AnalysisDefsTargets.CoarseDeGiorgi.weightedSolutions
#coarse_predicate AnalysisDefsTargets.CoarseDeGiorgi.weightedSubsolutions
#coarse_predicate AnalysisDefsTargets.CoarseDeGiorgiMathlib.weightedSolutions
#coarse_predicate AnalysisDefsTargets.CoarseDeGiorgiMathlib.weightedSubsolutions
