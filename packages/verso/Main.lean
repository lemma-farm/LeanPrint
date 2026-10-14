import LeanPrint.Core.Decode
import LeanPrint.Bridge.Legacy
import LeanPrint.Core.Validate
import LeanPrintVerso.Examples.Article

/-! Example article/PDF command using the supported Verso adapter.
The CLI owns file IO and LuaLaTeX invocation; these are not core requirements.
Python remains an independent experiment and regression oracle. -/

open Lean LeanPrint.Core

namespace LeanPrintVerso.CLI

private structure Args where
  input : System.FilePath
  output : System.FilePath
  format : String
  trace : Option System.FilePath := none
  strictLayout : Bool := false

private def usage : String :=
  "usage: leanprint-tex render PLAN.json --format tex|pdf --output FILE [--trace FILE] [--strict-layout]"

private def parseFlags (input : System.FilePath) : List String →
    Option System.FilePath → Option String → Option System.FilePath → Bool → Except String Args
  | [], some output, some format, trace, strict =>
      if format == "tex" || format == "pdf" then
        .ok {input, output, format, trace, strictLayout := strict}
      else .error usage
  | "--output" :: path :: rest, _, format, trace, strict =>
      parseFlags input rest (some path) format trace strict
  | "--format" :: format :: rest, output, _, trace, strict =>
      parseFlags input rest output (some format) trace strict
  | "--trace" :: path :: rest, output, format, _, strict =>
      parseFlags input rest output format (some path) strict
  | "--strict-layout" :: rest, output, format, trace, _ =>
      parseFlags input rest output format trace true
  | _, _, _, _, _ => .error usage

private def parseArgs : List String → Except String Args
  | "render" :: input :: rest => parseFlags input rest none none none false
  | _ => .error usage

private def liftResult (result : Except String α) : IO α :=
  match result with
  | .ok value => pure value
  | .error message => throw <| IO.userError message

private def loadPlan (input : System.FilePath) : IO PlannedDocument := do
  let json ← liftResult <| Json.parse (← IO.FS.readFile input)
  let schema ← liftResult <| json.getObjValAs? Nat "schema"
  if schema == 3 then
    liftResult <| decodePlan json
  else if schema == 2 || schema == 1 then
    let document ← liftResult <| LeanPrint.Bridge.Legacy.anyDocument json
    liftResult <| validate document
    let planned := plan document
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
        throw <| IO.userError s!"TeX compilation failed; see {output.withExtension "log"}"
    if strict && (log.splitOn "Overfull").length > 1 then
      throw <| IO.userError s!"TeX overflow warnings; see {output.withExtension "log"}"
    if strict && (log.splitOn "Missing character").length > 1 then
      throw <| IO.userError s!"TeX missing glyph warnings; see {output.withExtension "log"}"
    let stem := tex.fileStem.getD "document"
    let pdf := scratch / (stem ++ ".pdf")
    IO.FS.writeBinFile output (← IO.FS.readBinFile pdf)

def run (args : Args) : IO Unit := do
  let planned ← loadPlan args.input
  let result ← liftResult <| LeanPrintVerso.Examples.Article.renderWithTrace planned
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

end LeanPrintVerso.CLI

def main (argv : List String) : IO UInt32 := do
  if argv == ["--help"] || argv == ["-h"] then
    IO.println LeanPrintVerso.CLI.usage
    return 0
  try
    LeanPrintVerso.CLI.run (← LeanPrintVerso.CLI.liftResult
      (LeanPrintVerso.CLI.parseArgs argv))
    return 0
  catch error =>
    IO.eprintln s!"leanprint-tex: {error}"
    return 1
