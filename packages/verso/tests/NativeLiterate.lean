import LeanPrintVerso.Manual
import VersoManual.Literate

open Lean Verso Doc Verso.Genre Manual VersoLiterate
open LeanPrint.Core

private def litDoc : LitVersoDocString :=
  { text := #[.para #[.text "A literal module docstring."]],
    subsections := #[] }

private def litItem : ModuleItem' :=
  { range := none, kind := Name.anonymous,
    defines := #[], code := #[Code.verso 0 none litDoc] }

private def lit : LitMod :=
  { name := `LeanPrintLiterateProbe, contents := #[litItem] }

private def formula : Formula :=
  { tex := "x+y", source := some
      { file := "Literate.lean", startByte := 3, endByte := 6, text := "x+y" } }

def main : IO UInt32 := do
  let doc ← IO.ofExcept <| VersoLiterate.modToPage (g := Genre.Manual)
    lit #[.text "Literate probe"] "Literate probe" none
  let part := doc.toPart
  let part := { part with content :=
    (part.content.push (LeanPrintVerso.Manual.formulaBlock formula)) }
  let out : System.FilePath :=
    "/home/jaume/Projects/LeanPrint/experiments/verso/output/literate-test"
  let status ← manualMain part (options := [])
    (config := { destination := out, emitTeX := true,
                 emitHtmlSingle := .immediately, emitHtmlMulti := .no })
  if status != 0 then return status
  let html ← IO.FS.readFile (out / "html-single" / "index.html")
  let tex ← IO.FS.readFile (out / "tex" / "main.tex")
  if !((html.splitOn "literate-docstring").length > 1 &&
       (html.splitOn "data-source=\"x+y\"").length > 1 &&
       (tex.splitOn "x+y").length > 1) then
    IO.eprintln "literate conversion and native formula extension did not coexist"
    return 1
  IO.println "Manual literate docstring plus native formula HTML/TeX passed"
  return 0
