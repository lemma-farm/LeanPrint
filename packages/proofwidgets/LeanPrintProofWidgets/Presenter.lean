import LeanPrint.Export
import ProofWidgets.Presentation.Expr

public meta section

/-! Optional infoview presentation. The mathematical text comes from LeanPrint's
normal expression compiler in the original expression's local context. -/

namespace LeanPrintProofWidgets

open Lean ProofWidgets

/-- A safe display for expressions that the mathematical printer cannot present. -/
private def sourceCode (source : String) : Html :=
  .element "code" #[] #[.text source]

/-- A registered presentation that does not change the LeanPrint core or its data. -/
@[expr_presenter]
def presenter : ExprPresenter where
  userName := "LeanPrint mathematics"
  layoutKind := .block
  present e := do
    let e ← instantiateMVars e
    let source := (← PrettyPrinter.ppExpr e).pretty
    try
      let rendered ← ((LeanPrint.renderTex e).run {}).run' {}
      let tex := rendered.plain
      if tex.isEmpty || rendered.hasFallback then
        return sourceCode source
      return .ofComponent MarkdownDisplay { contents := "$$" ++ tex ++ "$$" } #[]
    catch _ =>
      return sourceCode source

end LeanPrintProofWidgets
