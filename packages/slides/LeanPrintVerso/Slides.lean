import LeanPrint.Core.Model
import LeanPrintVerso.Generic
import LeanPrintVerso.Html
import VersoSlides

/-! Adapter for the pinned VersoSlides genre. Its extension type is closed, so
we use the public trusted `ofHtml` node for generated HTML and keep the full
formula payload in an escaped data attribute. -/

namespace LeanPrintVerso.Slides

open LeanPrint.Core
open Verso.Doc

def formulaHtml (f : Formula) : _root_.Verso.Output.Html :=
  LeanPrintVerso.Html.formula f "span"

def formulaBlock (f : Formula) : Block VersoSlides.Slides :=
  .other (.ofHtml (LeanPrintVerso.Html.formula f "div")) #[]

def formulaInline (f : Formula) : Inline VersoSlides.Slides :=
  .other (.ofHtml (formulaHtml f)) #[]

def css : VersoSlides.CssFile :=
  { filename := "leanprint-math.css",
    contents := { css := ".leanprint-math { overflow-x: auto; }" } }

def config (base : VersoSlides.Config := {}) : VersoSlides.Config :=
  { base with extraCss := base.extraCss.push css }

def embedDeclaration (d : PlannedDeclaration) :
    LeanPrintVerso.Generic.EmbeddedDeclaration VersoSlides.Slides :=
  LeanPrintVerso.Generic.embedDeclarationWith formulaInline formulaBlock d

def projectDocument (plan : PlannedDocument) :
    Except String (LeanPrintVerso.Generic.Projection VersoSlides.Slides) :=
  LeanPrintVerso.Generic.projectDocumentWith formulaInline formulaBlock plan

def projectFlatDocument (plan : PlannedDocument) :
    LeanPrintVerso.Generic.Projection VersoSlides.Slides :=
  LeanPrintVerso.Generic.projectFlatDocumentWith formulaInline formulaBlock plan

end LeanPrintVerso.Slides
