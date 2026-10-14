import LeanPrintVerso.TeXBody
import LeanPrintVerso.Examples.Article
import LeanPrintVerso.RenderTeX

open LeanPrint.Core Verso.Output

private def document : Document := {
  title := "Host & title"
  blocks := #[.paragraph "A host-owned document.", .formula {tex := "x=x"}]
}

def main : IO Unit := do
  let planned := plan document
  let body ← IO.ofExcept <| LeanPrintVerso.TeXBody.renderWithTrace planned
  let article ← IO.ofExcept <| LeanPrintVerso.Examples.Article.renderWithTrace planned
  let compatibility ← IO.ofExcept <| LeanPrintVerso.RenderTeX.renderWithTrace planned
  let contains (text part : String) := (text.splitOn part).length > 1
  for forbidden in #["\\documentclass", "\\begin{document}", "\\setmainfont", "\\pagestyle"] do
    if contains body.asString forbidden || contains LeanPrintVerso.TeXBody.defaultStyle forbidden then
      throw <| IO.userError s!"Document host policy leaked into TeX body/style: {forbidden}"
  unless contains body.asString "x=x" && contains body.asString "A host-owned document." do
    throw <| IO.userError "Embedding lost mathematical/prose content"
  unless article.trace == body.trace && compatibility.trace == body.trace &&
      article.asString == compatibility.asString && contains article.asString body.asString do
    throw <| IO.userError "Example assembly changed traversal or body output"
  let customHost : TeX := .seq #[.raw "\\documentclass{report}\n\\begin{document}\n",
    body.body, .raw "\\end{document}\n"]
  unless contains customHost.asString "\\documentclass{report}" &&
      !contains customHost.asString "a4paper" do
    throw <| IO.userError "Embedding selected the example's document class"
  IO.println "TeX embedding: body independence, host wrapper, compatibility and trace checks passed"
