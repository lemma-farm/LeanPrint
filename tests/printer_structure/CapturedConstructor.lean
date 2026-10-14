import AnalysisDefsTargets.NavierStokes

open Lean Meta Elab Command LeanTeX LeanPrint

/-- Replay the actual selected entry's entire presentation context, then invoke
its production declaration exporter rather than only printing its definition. -/
elab "#captured_constructor " declaration:ident : command => do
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
  unless (tex.splitOn "\\mathit{amplitude}:=\\\\&\\quad ").length == 2 do
    throwError "Captured constructor lost the amplitude caption/value boundary: {tex}"
  liftIO <| IO.FS.writeFile ("output/acceptance/" ++ name.toString.replace "." "-" ++ "-captured.json") result.pretty

#captured_constructor NavierStokes.LinearWaveBounds.WaveCoefficients.corrected
