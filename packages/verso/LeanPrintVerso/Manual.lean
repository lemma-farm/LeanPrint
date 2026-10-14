import LeanPrint.Core.Model
import LeanPrintVerso.Generic
import LeanPrintVerso.Html
import VersoManual

/-! A native external Manual extension. Verso's registered callbacks handle traversal,
HTML, TeX, and assets; this module neither replaces nor copies genre dispatch. -/

open Lean Verso Doc
open Verso.Genre Manual

namespace LeanPrintVerso.Manual

open LeanPrint.Core

private def partTeX : LeanPrintVerso.Generic.PartView →
    Verso.Doc.TeX.TeXT Genre.Manual (ReaderT ExtensionImpls (BuildLogT IO)) Verso.Output.TeX
  | .math tex => pure (.raw ("$" ++ tex ++ "$"))
  | .fallback lean =>
      Verso.Doc.TeX.verbatimInline (.raw <| Verso.Doc.TeX.escapeForVerbatim lean)

/-- Render one planned formula through the Manual TeX extension callback. -/
def formulaTeX (f : Formula) :
    Verso.Doc.TeX.TeXT Genre.Manual (ReaderT ExtensionImpls (BuildLogT IO)) Verso.Output.TeX := do
  match LeanPrintVerso.Generic.formulaView f with
  | .single (.math tex) =>
      return .raw (if f.display then "\\[" ++ tex ++ "\\]" else "$" ++ tex ++ "$")
  | .single (.fallback lean) => partTeX (.fallback lean)
  | .splitEquation lhs rhs =>
      let l ← partTeX lhs
      let r ← partTeX rhs
      let contents : Verso.Output.TeX := .seq #[l, .text " := ", r]
      return if f.display then .seq #[.raw "\\begin{center}", contents, .raw "\\end{center}"]
        else contents

block_extension Block.formula (f : Formula) where
  data := toJson f
  traverse _ _ _ := pure none
  extraCssFiles := Std.HashSet.ofArray #[
    { filename := "leanprint-math.css",
      contents := { css := ".leanprint-math { overflow-x: auto; }" } }
  ]
  toHtml :=
    some <| fun _ _ _ data _ => do
      match fromJson? (α := Formula) data with
      | .error e => Verso.reportError e; pure .empty
      | .ok f => pure (LeanPrintVerso.Html.formula f "div")
  toTeX :=
    some <| fun _ _ _ data _ => do
      match fromJson? (α := Formula) data with
      | .error e => Verso.reportError e; pure .empty
      | .ok f => formulaTeX f

inline_extension Inline.formula (f : Formula) where
  data := toJson f
  traverse _ _ _ := pure none
  toHtml :=
    some <| fun _ _ data _ => do
      match fromJson? (α := Formula) data with
      | .error e => Verso.reportError e; pure .empty
      | .ok f => pure (LeanPrintVerso.Html.formula f "span")
  toTeX :=
    some <| fun _ _ data _ => do
      match fromJson? (α := Formula) data with
      | .error e => Verso.reportError e; pure .empty
      | .ok f => formulaTeX f

def formulaBlock (f : Formula) : Doc.Block Genre.Manual :=
  .other (Block.formula f) #[]

def formulaInline (f : Formula) : Doc.Inline Genre.Manual :=
  .other (Inline.formula f) #[]

/-- Full statement blocks for a host-owned reading panel. The returned
occurrence key is suitable for that panel's own navigation context. -/
def embedDeclaration (d : PlannedDeclaration) :
    LeanPrintVerso.Generic.EmbeddedDeclaration Genre.Manual :=
  LeanPrintVerso.Generic.embedDeclarationWith formulaInline formulaBlock d

def projectDocument (plan : PlannedDocument) :
    Except String (LeanPrintVerso.Generic.Projection Genre.Manual) :=
  LeanPrintVerso.Generic.projectDocumentWith formulaInline formulaBlock plan

def projectFlatDocument (plan : PlannedDocument) :
    LeanPrintVerso.Generic.Projection Genre.Manual :=
  LeanPrintVerso.Generic.projectFlatDocumentWith formulaInline formulaBlock plan

end LeanPrintVerso.Manual
