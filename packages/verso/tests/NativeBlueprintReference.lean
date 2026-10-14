import LeanPrint.Reference
import LeanPrintVerso.Manual

open Lean Verso Doc Verso.Genre Manual
open LeanPrint.Core

namespace BlueprintProbe

private def referenceJson : Json := Json.mkObj [
  ("mode", toJson "reference"), ("schema", toJson (1 : Nat)),
  ("title", toJson "Blueprint reference"),
  ("declarations", toJson (#[Json.mkObj [
    ("kind", toJson "theorem"), ("name", toJson "Example.theorem"),
    ("line", toJson (7 : Nat)), ("writtenAs", toJson "x+y"),
    ("source", toJson "theorem example : True := by trivial"),
    ("doc", toJson "A reference entry.")]] : Array Json)) ]

private def formula : Formula :=
  { tex := "x+y", source := some
      { file := "Blueprint.lean", startByte := 10, endByte := 13, text := "x+y" } }

private def fallback : Formula :=
  { tex := "\\LeanCode{unknown_reference}",
    leanFallback := some "unknown_reference" }

def run : IO Unit := do
  let part ← IO.ofExcept <| LeanPrint.Reference.document referenceJson
  let part := { part with content := part.content ++ #[
    LeanPrintVerso.Manual.formulaBlock formula,
    LeanPrintVerso.Manual.formulaBlock fallback] }
  let out : System.FilePath :=
    "/home/jaume/Projects/LeanPrint/experiments/verso/output/blueprint-test"
  let status ← manualMain part (by exact extension_impls%) []
    { destination := out, emitTeX := true,
      emitHtmlSingle := .immediately, emitHtmlMulti := .no }
  unless status == 0 do throw <| IO.userError "Reference manualMain failed"
  let html ← IO.FS.readFile (out / "html-single" / "index.html")
  let tex ← IO.FS.readFile (out / "tex" / "main.tex")
  unless (html.splitOn "Example.theorem").length > 1 &&
      (html.splitOn "leanprint-math").length > 1 &&
      (html.splitOn "data-source=\"x+y\"").length > 1 &&
      (html.splitOn "<code class=\"leanprint-fallback\">unknown_reference</code>").length > 1 &&
      (tex.splitOn "x+y").length > 1 &&
      (tex.splitOn "unknown_reference").length > 1 &&
      !(tex.splitOn "LeanCode").length > 1 do
    throw <| IO.userError "Reference and LeanPrint extensions did not coexist"
  IO.println "Blueprint-style Reference Manual and native formula HTML/TeX passed"

end BlueprintProbe

#eval BlueprintProbe.run
