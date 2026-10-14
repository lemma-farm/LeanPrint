import LeanPrintVerso.Manual
import LeanPrintVerso.Generic
import LeanPrintVerso.Blog
import VersoManual.Literate
import VersoBlog.LiterateModuleDocs
import VersoBlog.Traverse
import VersoBlog.Template

open Lean Verso Doc Verso.Genre Manual VersoLiterate
open LeanPrint.Core

private def source : LeanPrint.Core.SourceSpan :=
  { file := "Literate.lean", startByte := 3, endByte := 6, text := "x+y" }

private def formula : Formula :=
  { tex := "x+y", source := some source, provenance := .literal source }

private def fallback : Formula :=
  { tex := "\\LeanCode{unknown_x}", leanFallback := some "unknown_x",
    source := some source }

private def litDoc : LitVersoDocString :=
  { text := #[
      .para #[.text "A literal module docstring with math: ",
        LeanPrintVerso.Generic.formulaInline (g := VersoLiterate.Literate) formula],
      -- The loader drops the opaque data wrapper, but its code child survives.
      .other (.data (toJson fallback)) #[
        LeanPrintVerso.Generic.formulaBlock (g := VersoLiterate.Literate) fallback],
      .para #[.text "Exact source: ",
        LeanPrintVerso.Generic.literalInline (g := VersoLiterate.Literate) source]],
    subsections := #[] }

private def litItem : ModuleItem' :=
  { range := none, kind := Name.anonymous,
    defines := #[], code := #[Code.verso 0 none litDoc] }

private def lit : LitMod :=
  { name := `LeanPrintLiterateProbe, contents := #[litItem] }

def main : IO UInt32 := do
  let doc ← IO.ofExcept <| VersoLiterate.modToPage (g := Genre.Manual)
    lit #[.text "Literate probe"] "Literate probe" none
  let part := doc.toPart
  let out : System.FilePath :=
    "/home/jaume/Projects/LeanPrint/experiments/verso/output/literate-test"
  let status ← manualMain part (options := [])
    (config := { destination := out, emitTeX := true,
                 emitHtmlSingle := .immediately, emitHtmlMulti := .no })
  if status != 0 then return status
  let html ← IO.FS.readFile (out / "html-single" / "index.html")
  let tex ← IO.FS.readFile (out / "tex" / "main.tex")
  if !((html.splitOn "literate-docstring").length > 1 &&
       (html.splitOn "math inline").length > 1 &&
       (html.splitOn "<code>unknown_x</code>").length > 1 &&
       (html.splitOn "Exact source: <code>x+y</code>").length > 1 &&
       (tex.splitOn "$x+y$").length > 1 &&
       (tex.splitOn "unknown_x").length > 1 &&
       !(tex.splitOn "LeanCode").length > 1) then
    IO.eprintln "Manual literate docstring lost math, source or code fallback"
    return 1
  let blog ← IO.ofExcept <| VersoLiterate.modToPage (g := Verso.Genre.Blog.Page)
    lit #[.text "Blog literate probe"] "Blog literate probe" none
  let components := LeanPrintVerso.Blog.components
  let ctxt : Verso.Genre.Blog.TraverseContext := { config := {}, components }
  let state : Verso.Genre.Blog.TraverseState := { remoteContent := {} }
  let result ← Verso.withLogger fun logger => do
    let (((blogHtml, _hover), _componentState)) ←
      (Verso.Genre.Blog.Page.toHtml (m := Verso.Genre.Blog.ComponentM)
        {} ctxt state {} {} {} blog.toPart .empty
        |>.run components |>.run {}) |>.run logger
    let rendered := blogHtml.asString
    IO.FS.writeFile
      "/home/jaume/Projects/LeanPrint/experiments/verso/output/blog-literate.html"
      rendered
    if !((rendered.splitOn "<code class=\"math inline\">x+y</code>").length > 1 &&
         (rendered.splitOn "<code>unknown_x</code>").length > 1 &&
         (rendered.splitOn "Exact source: <code>x+y</code>").length > 1 &&
         !(rendered.splitOn "LeanCode").length > 1) then
      throw <| IO.userError "Blog literate docstring lost math, source or code fallback"
  IO.println "Manual and Blog literate docstrings preserved math, exact source text and code fallback"
  return result
