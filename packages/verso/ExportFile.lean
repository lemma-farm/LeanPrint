import LeanPrint.Compiler
import Lean.Elab.Frontend

/-! The file compiler runs in the source project's Lean process. Its only output
boundary with the separately built Verso renderer is the canonical document plan. -/
open Lean Lean.Elab LeanPrint

namespace LeanPrint.FileCompiler

private def command (input : Parser.InputContext) (state : Command.State)
    (action : Command.CommandElabM α) : IO α := do
  let context : Command.Context := {
    fileName := input.fileName, fileMap := input.fileMap, cmdPos := 0,
    snap? := none, cancelTk? := none }
  match ← ((action context).run state).toIO' with
  | .ok (value, _) => pure value
  | .error error => throw <| IO.userError (← error.toMessageData.toString)

private partial def snapshots (snap : Language.Lean.CommandParsedSnapshot)
    (result : Array Command.State := #[]) : Array Command.State :=
  let result := result.push snap.elabSnap.resultSnap.get.cmdState
  match snap.nextCmdSnap? with
  | some next => snapshots next.get result
  | none => result

unsafe def run (sourcePath setupPath outputPath : System.FilePath) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let input := Parser.mkInputContext (← IO.FS.readFile sourcePath) sourcePath.toString
  let setup ← ModuleSetup.load setupPath
  setup.dynlibs.forM Lean.loadDynlib
  let options := setup.options.toOptions |>.setBool `internal.cmdlineSnapshots false
  let snap ← Language.Lean.process (fun header => do
    let imports := setup.imports?.getD header.imports
    -- Add presentation hooks through the setup, without modifying source bytes.
    let imports := if imports.any (·.module == `LeanPrint.Compiler) then imports else
      imports.push { module := `LeanPrint.Compiler }
    return .ok {
      mainModuleName := setup.name, package? := setup.package?,
      isModule := setup.isModule || header.isModule, imports,
      opts := options, importArts := setup.importArts, plugins := setup.plugins }) none
    { input with }
  if ← (Language.toSnapshotTree snap).runAndReport options false {} then
    throw <| IO.userError s!"Lean reported errors in {sourcePath}"
  let some parsed := snap.result? | throw <| IO.userError "Lean could not parse the module header"
  let some header := parsed.processedSnap.get.result?
    | throw <| IO.userError "Lean could not load the module imports"
  let states := snapshots header.firstCmdSnap.get
  let some state := states.back? | throw <| IO.userError "Lean produced no command state"
  let title := sourcePath.fileStem.getD setup.name.toString
  let contexts := states.map fun state =>
    Compiler.capturePresentationContextFrom state.env state.scopes.head!.opts
  let compilation ← command input state <|
    Compiler.compileSourceDocument contexts title { fieldDescriptions := .display }
  for diagnostic in compilation.document.diagnostics do
    IO.eprintln s!"leanprint: {diagnostic.message}"
  IO.FS.writeFile outputPath (compilation.toJson.compress ++ "\n")

end LeanPrint.FileCompiler

unsafe def main : List String → IO UInt32
  | [source, setup, output] => do
      try
        LeanPrint.FileCompiler.run source setup output
        return 0
      catch error =>
        IO.eprintln s!"leanprint: {error}"
        return 1
  | _ => do
      IO.eprintln "usage: ExportFile.lean SOURCE SETUP_JSON OUTPUT_PLAN"
      return 2
