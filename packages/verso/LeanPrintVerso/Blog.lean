import LeanPrint.Core.Model
import LeanPrintVerso.Generic
import LeanPrintVerso.Html
import VersoBlog.Component

/-! Native Blog components work for both Page and Post through `BlogGenre`.
The Blog renderer's existing component registry performs dispatch. -/

open Lean Verso Doc
open Verso.Genre Blog

namespace LeanPrintVerso.Blog

open LeanPrint.Core

def formula : Unit := ()

@[block_component formula]
def formulaBlockComponent : BlockComponent where
  cssFiles := #[("leanprint-math.css", ".leanprint-math { overflow-x: auto; }")]
  toHtml _ data _ _ _ := do
    match fromJson? (α := Formula) data with
    | .error e => Verso.reportError e; pure .empty
    | .ok f => pure (LeanPrintVerso.Html.formula f "div")

@[inline_component formula]
def formulaInlineComponent : InlineComponent where
  toHtml _ data _ _ := do
    match fromJson? (α := Formula) data with
    | .error e => Verso.reportError e; pure .empty
    | .ok f => pure (LeanPrintVerso.Html.formula f "span")

def formulaBlock {g : Genre} [BlogGenre g] (f : Formula) : Doc.Block g :=
  BlogGenre.blockComponent `LeanPrintVerso.Blog.formula (toJson f) #[]

def formulaInline {g : Genre} [BlogGenre g] (f : Formula) : Doc.Inline g :=
  BlogGenre.inlineComponent `LeanPrintVerso.Blog.formula (toJson f) #[]

def components : Components := Components.fromLists
  [(`LeanPrintVerso.Blog.formula, formulaBlockComponent)]
  [(`LeanPrintVerso.Blog.formula, formulaInlineComponent)]

def embedDeclaration {g : Genre} [BlogGenre g] (d : PlannedDeclaration) :
    LeanPrintVerso.Generic.EmbeddedDeclaration g :=
  LeanPrintVerso.Generic.embedDeclarationWith formulaInline formulaBlock d

def projectDocument {g : Genre} [BlogGenre g] (plan : PlannedDocument) :
    Except String (LeanPrintVerso.Generic.Projection g) :=
  LeanPrintVerso.Generic.projectDocumentWith formulaInline formulaBlock plan

def projectFlatDocument {g : Genre} [BlogGenre g] (plan : PlannedDocument) :
    LeanPrintVerso.Generic.Projection g :=
  LeanPrintVerso.Generic.projectFlatDocumentWith formulaInline formulaBlock plan

end LeanPrintVerso.Blog
