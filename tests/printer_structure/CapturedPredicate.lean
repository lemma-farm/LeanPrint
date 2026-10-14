import AnalysisDefsTargets.CoarseDeGiorgi
import AnalysisDefsTargets.CoarseDeGiorgiMathlib

open Lean Meta Elab Command LeanTeX LeanPrint

/-- Replay the actual selected entry's entire presentation context, then invoke
its production declaration exporter rather than only printing its definition. -/
elab "#captured_predicate " declaration:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo declaration
  let selection := entries.getState (← getEnv)
  let some entry := selection.find? (·.name == name) | throwError "No captured entry for {name}"
  let result ← liftTermElabM do
    let base ← restorePrinterSnapshot (← getEnv) entry.printerSnapshot
    let base ← restoreProfileSnapshot base entry.profileSnapshot
    let exposed := selection.foldl (fun env item =>
      views.addEntry env (`exposed ++ item.name, {kind := "exposed", tex := ""}))
      (views.modifyState base fun _ => entry.viewsState)
    let env := presentationOverrides.modifyState exposed (fun _ => entry.overrides)
    let env := schemaFieldNames.modifyState env (fun _ => entry.fieldNames)
    withEnv (notationRules.modifyState env (fun _ => entry.notations)) <|
      withOptions (·.setBool `LeanTeX.navigation true) <|
        ((LeanPrint.declaration entry.name).run {familySubscripts := false, allowShadowing := false}).run' {}
  let .ok definition := result.getObjVal? "definition" | throwError "No definition"
  let .ok body := definition.getObjVal? "body" | throwError "No definition body"
  let .ok tex := body.getObjValAs? String "tex" | throwError "No body TeX"
  unless (tex.splitOn "\\bigm|").length > 1 do
    throwError "Captured entry lost scoped predicate layout: {tex}"
  let implications := (tex.splitOn "\\implies").length - 1
  unless implications == (if name.getString! == "weightedSubsolutions" then 2 else 1) do
    throwError "Captured entry changed implication count: {tex}"
  liftIO <| IO.FS.writeFile ("output/acceptance/" ++ name.toString.replace "." "-" ++ "-captured.json") result.pretty

#captured_predicate AnalysisDefsTargets.CoarseDeGiorgi.weightedSolutions
#captured_predicate AnalysisDefsTargets.CoarseDeGiorgi.weightedSubsolutions
#captured_predicate AnalysisDefsTargets.CoarseDeGiorgiMathlib.weightedSolutions
#captured_predicate AnalysisDefsTargets.CoarseDeGiorgiMathlib.weightedSubsolutions
