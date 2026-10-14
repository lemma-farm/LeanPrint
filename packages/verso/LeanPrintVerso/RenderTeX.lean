import LeanPrintVerso.Examples.Article

/-! Compatibility entry point for the original complete article renderer.
New embedding hosts should import `LeanPrintVerso.TeXBody`; the PDF example
and CLI use `LeanPrintVerso.Examples.Article` explicitly. -/
namespace LeanPrintVerso.RenderTeX

abbrev Result := LeanPrintVerso.Examples.Article.Result

def Result.asString (result : Result) : String := result.document.asString

def renderWithTrace (document : LeanPrint.Core.PlannedDocument)
    (options : LeanPrintVerso.TeXBody.Options := {}) : Except String Result :=
  LeanPrintVerso.Examples.Article.renderWithTrace document options

def render (document : LeanPrint.Core.PlannedDocument)
    (options : LeanPrintVerso.TeXBody.Options := {}) : Except String String :=
  LeanPrintVerso.Examples.Article.render document options

end LeanPrintVerso.RenderTeX
