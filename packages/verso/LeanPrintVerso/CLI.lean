import LeanPrint.Core.Decode
import LeanPrint.Bridge.Legacy
import LeanPrint.Core.Validate
import LeanPrintVerso.Examples.Article
import LeanPrintVerso.Examples.Specification

/-! File-to-PDF command using Lake's project environment and the native Verso
adapter. The saved-plan renderer remains available to embedding hosts. -/

open Lean LeanPrint.Core

namespace LeanPrintVerso.CLI

private structure Args where
  input : System.FilePath
  output : System.FilePath
  format : String
  trace : Option System.FilePath := none
  strictLayout : Bool := false
  specification : Option System.FilePath := none

private def usage : String :=
  "usage: leanprint FILE.lean [-o FILE.pdf]\n\n" ++
  "Finds the owning Lake project, compiles the source, and writes FILE.pdf.\n" ++
  "Saved plans: leanprint render INPUT.json --format tex|pdf --output FILE [--trace FILE] [--strict-layout] [--spec FILE.json]"

private def parseFlags (input : System.FilePath) : List String →
    Option System.FilePath → Option String → Option System.FilePath → Bool →
    Option System.FilePath → Except String Args
  | [], some output, some format, trace, strict, specification =>
      if format == "tex" || format == "pdf" then
        .ok {input, output, format, trace, strictLayout := strict, specification}
      else .error usage
  | "--output" :: path :: rest, _, format, trace, strict, spec =>
      parseFlags input rest (some path) format trace strict spec
  | "--format" :: format :: rest, output, _, trace, strict, spec =>
      parseFlags input rest output (some format) trace strict spec
  | "--trace" :: path :: rest, output, format, _, strict, spec =>
      parseFlags input rest output format (some path) strict spec
  | "--strict-layout" :: rest, output, format, trace, _, spec =>
      parseFlags input rest output format trace true spec
  | "--spec" :: path :: rest, output, format, trace, strict, _ =>
      parseFlags input rest output format trace strict (some path)
  | _, _, _, _, _, _ => .error usage

private def parseArgs : List String → Except String Args
  | "render" :: input :: rest => parseFlags input rest none none none false none
  | _ => .error usage

private def liftResult (result : Except String α) : IO α :=
  match result with
  | .ok value => pure value
  | .error message => throw <| IO.userError message

private def loadPlan (input : System.FilePath) (policy : Option Policy) : IO PlannedDocument := do
  let json ← liftResult <| Json.parse (← IO.FS.readFile input)
  let schema ← liftResult <| json.getObjValAs? Nat "schema"
  if schema == 3 then
    if policy.isSome then
      throw <| IO.userError "Presentation settings require source JSON; an existing plan already contains its editorial decisions. Use only body/article settings, or recompile with the desired presentation policy."
    liftResult <| decodePlan json
  else if schema == 2 || schema == 1 then
    let document ← liftResult <| LeanPrint.Bridge.Legacy.anyDocument json
    liftResult <| validate document
    let planned := plan document (policy.getD {})
    liftResult <| validatePlannedDocument planned
    pure planned
  else throw <| IO.userError s!"Unsupported LeanPrint schema: {schema}"

private def ensureParent (path : System.FilePath) : IO Unit :=
  if let some parent := path.parent then IO.FS.createDirAll parent else pure ()

private def compilePdf (tex output : System.FilePath) (strict : Bool) : IO Unit := do
  IO.FS.withTempDir fun scratch => do
    let mut log := ""
    for _ in [:2] do
      let run ← IO.Process.output {
        cmd := "lualatex"
        args := #["-interaction=nonstopmode", "-halt-on-error", "-no-shell-escape", "-output-directory",
          scratch.toString, tex.toString]
        cwd := tex.parent
        env := #[("SOURCE_DATE_EPOCH", some "0"), ("FORCE_SOURCE_DATE", some "1")]
      }
      log := run.stdout ++ run.stderr
      IO.FS.writeFile (output.withExtension "log") log
      if run.exitCode != 0 then
        throw <| IO.userError s!"LuaLaTeX failed:\n{log}"
    if strict && (log.splitOn "Overfull").length > 1 then
      throw <| IO.userError s!"TeX overflow warnings; see {output.withExtension "log"}"
    if strict && (log.splitOn "Missing character").length > 1 then
      throw <| IO.userError s!"TeX missing glyph warnings; see {output.withExtension "log"}"
    let stem := tex.fileStem.getD "document"
    let pdf := scratch / (stem ++ ".pdf")
    IO.FS.writeBinFile output (← IO.FS.readBinFile pdf)

def run (args : Args) : IO Unit := do
  let spec ← match args.specification with
    | none => pure ({} : LeanPrintVerso.Examples.Specification)
    | some path => do
      let source ← IO.FS.readFile path
      let json ← liftResult <| Json.parse source
      liftResult <| LeanPrintVerso.Examples.Specification.fromJson json
  let planned ← loadPlan args.input spec.presentation
  let result ← liftResult <| LeanPrintVerso.Examples.Article.renderWithTrace
    planned spec.bodyOptions spec.article
  let cwd ← IO.currentDir
  let output := if args.output.isAbsolute then args.output else cwd / args.output
  let tex := if args.format == "pdf" then output.withExtension "tex" else output
  ensureParent tex
  IO.FS.writeFile tex result.asString
  if let some trace := args.trace then
    let trace := if trace.isAbsolute then trace else cwd / trace
    ensureParent trace
    IO.FS.writeFile trace ((toJson result.trace).pretty ++ "\n")
  if args.format == "pdf" then
    ensureParent output
    compilePdf tex output args.strictLayout
  IO.println output.toString

/-- One generic compiler worker is embedded in the executable, so installation
does not need per-document drivers or a second executable's compiler ABI. -/
private def exportWorker : String := include_str "../ExportFile.lean"

private partial def projectRoot (directory : System.FilePath) : IO System.FilePath := do
  if (← (directory / "lakefile.lean").pathExists) ||
      (← (directory / "lakefile.toml").pathExists) then
    return directory
  if let some parent := directory.parent then
    if parent != directory then return ← projectRoot parent
  throw <| IO.userError "No Lake project found above the source file (expected lakefile.lean or lakefile.toml)."

private def lakeOutput (project : System.FilePath) (args : Array String) : IO String := do
  let result ← IO.Process.output {cmd := "lake", args, cwd := some project}
  if !result.stderr.isEmpty then (← IO.getStderr).putStr result.stderr
  if result.exitCode != 0 then
    throw <| IO.userError s!"Lake failed (exit {result.exitCode}):\n{result.stdout}"
  return result.stdout

private def buildFile (input : System.FilePath) (destination : Option System.FilePath) : IO Unit := do
  unless input.extension == some "lean" do
    throw <| IO.userError "Expected a .lean source file."
  let source ← IO.FS.realPath input
  let project ← projectRoot (source.parent.getD source)
  let output := destination.getD (source.withExtension "pdf")
  unless output.extension == some "pdf" do
    throw <| IO.userError "The output must be a .pdf file."
  IO.eprintln s!"Building {source.fileName.getD source.toString}"
  IO.FS.withTempDir fun scratch => do
    let setup := scratch / "setup.json"
    IO.FS.writeFile setup (← lakeOutput project #["setup-file", source.toString])
    let worker := scratch / "LeanPrintExport.lean"
    IO.FS.writeFile worker exportWorker
    let plan := scratch / "plan.json"
    let compilation ← lakeOutput project #["lean", worker.toString, "--", "--run",
      worker.toString, source.toString, setup.toString, plan.toString]
    if !compilation.isEmpty then (← IO.getStderr).putStr compilation
    let planned ← loadPlan plan none
    let rendered ← liftResult <| LeanPrintVerso.Examples.Article.renderWithTrace planned
    let tex := scratch / "document.tex"
    let pdf := scratch / "document.pdf"
    IO.FS.writeFile tex rendered.asString
    compilePdf tex pdf false
    ensureParent output
    IO.FS.writeBinFile output (← IO.FS.readBinFile pdf)
  IO.println output.toString

end LeanPrintVerso.CLI

def LeanPrintVerso.CLI.main (argv : List String) : IO UInt32 := do
  if argv == ["--help"] || argv == ["-h"] then
    IO.println LeanPrintVerso.CLI.usage
    return 0
  try
    match argv with
    | [input] => LeanPrintVerso.CLI.buildFile input none
    | [input, "-o", output] | [input, "--output", output] =>
      LeanPrintVerso.CLI.buildFile input (some output)
    | _ => LeanPrintVerso.CLI.run (← LeanPrintVerso.CLI.liftResult
        (LeanPrintVerso.CLI.parseArgs argv))
    return 0
  catch error =>
    IO.eprintln s!"leanprint: {error}"
    return 1
