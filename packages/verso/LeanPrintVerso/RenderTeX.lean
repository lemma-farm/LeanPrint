import LeanPrintVerso.Examples.Article

/-! Compatibility entry point for the original complete article renderer.
New embedding hosts should import `LeanPrintVerso.TeXBody`; the PDF example
and CLI use `LeanPrintVerso.Examples.Article` explicitly. -/
namespace LeanPrintVerso.RenderTeX

abbrev Result := LeanPrintVerso.Examples.Article.Result

def Result.asString (result : Result) : String := result.document.asString

def renderWithTrace := LeanPrintVerso.Examples.Article.renderWithTrace

def render := LeanPrintVerso.Examples.Article.render

end LeanPrintVerso.RenderTeX
