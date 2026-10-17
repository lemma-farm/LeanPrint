import LeanPrintVerso.Interactive

open Lean Verso Doc
open Verso.Genre Manual
open LeanPrint.Core

private def sourceSpan : LeanPrint.Core.SourceSpan :=
  { file := "Probe.lean", startByte := 0, endByte := 9,
    text := "</script>" }

private def linked : Formula :=
  { tex := "x+y", references := #["binder-x"],
    source := some sourceSpan, fragments := #[
      .reference { id := "101", declaration := some "Example.x" }
        #[.text "x"], .text "+y"] }

private def binder : Binding :=
  { id := "binder-x", name := "x", display := { tex := "x:X" },
    type := { tex := "X" } }

private def declaration : LeanPrint.Core.Declaration :=
  { id := "Example.lemma", title := "Example lemma", kind := .theorem,
    context := #[binder], body := .formula linked }

private def planned (withFallback : Bool := false) : PlannedDeclaration :=
  let formula : Formula := if withFallback then
    { linked with
      tex := "x+y+\\texttt{mystery}"
      fragments := linked.fragments ++ #[.text "+", .fallback "\\texttt{mystery}" "mystery"] }
    else linked
  let blocks : Array PlannedBlock := (LeanPrint.Core.plan
    { title := "Reading panels", blocks := #[.declaration {declaration with body := .formula formula}] }).blocks
  match blocks[0]! with
  | .declaration d => d
  | _ => default

private def page : Part Genre.Manual := .mk
  #[.text "Two reading panels"] "Two reading panels" none
  #[LeanPrintVerso.Interactive.declaration (planned false) "host-a",
    LeanPrintVerso.Interactive.declaration (planned true) "host-b"] #[]

def main : IO UInt32 := do
  let runtime ← IO.FS.readFile
    "web/dist/leanprint-runtime.js"
  let out : System.FilePath :=
    "output/native-hosts/interactive-test"
  let config := LeanPrintVerso.Interactive.withRuntimeAsset
    { destination := out, emitTeX := true,
      emitHtmlSingle := .immediately, emitHtmlMulti := .no } runtime
  let status ← manualMain page (options := []) (config := config)
  if status != 0 then return status
  let html ← IO.FS.readFile (out / "html-single" / "index.html")
  let tex ← IO.FS.readFile (out / "tex" / "main.tex")
  let script ← IO.FS.readFile
    (out / "html-single" / "-verso-data" / s!"leanprint-runtime-{hash runtime}.js")
  let has (s needle : String) := (s.splitOn needle).length > 1
  unless has html "host-a" && has html "host-b" &&
      (html.splitOn "class=\"leanprint-plan\"").length == 3 &&
      has html "101" && has html "binder-x" &&
      has html "\\u003c/script>" &&
      (tex.splitOn "Example lemma").length == 3 &&
      (tex.splitOn "Parameters").length == 3 &&
      (tex.splitOn "x:X").length == 3 &&
      has script "LeanPrintRuntime" do
    IO.eprintln "interactive native embedding or asset failed"
    return 1
  IO.println "Two native Manual reading panels with static TeX and runtime asset passed"
  return 0
