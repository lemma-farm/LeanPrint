import LeanPrintVerso.Generic
import Verso.Output.Html

/-! Shared HTML view used by Manual, Slides, and Blog adapters. -/

namespace LeanPrintVerso.Html

open LeanPrint.Core
open Verso.Output

private def part (display : Bool) : Generic.PartView → Html
  | .math tex =>
      .tag "code" #[("class", if display then "math display" else "math inline")]
        (.text true tex)
  | .fallback lean =>
      .tag "code" #[("class", "leanprint-fallback")] (.text true lean)

def formulaContent (f : Formula) : Html :=
  match Generic.formulaView f with
  | .single view => part f.display view
  | .splitEquation lhs rhs =>
      .tag "span" #[("class", if f.display then "leanprint-equation display"
        else "leanprint-equation inline")]
        (.seq #[part false lhs, .text true " := ", part false rhs])

def navigationData (f : Formula) : Lean.Json :=
  Lean.Json.mkObj [
    ("fragments", Lean.toJson f.fragments),
    ("equation", (f.equation.map fun eqn => Lean.Json.mkObj [
      ("lhs", Lean.toJson eqn.lhs.fragments),
      ("rhs", Lean.toJson eqn.rhs.fragments)]).getD Lean.Json.null) ]

/-- The optional context belongs to this rendering instance, not to a global
resolver. A host may bind actions under its own container using these typed
fragments; stock Verso KaTeX output does not create per-term hit targets. -/
def formula (f : Formula) (wrapper : String)
    (context : Option Lean.Json := none) : Html :=
  let attrs := #[("class", "leanprint-math"),
    ("data-source", f.source.map (·.text) |>.getD ""),
    ("data-formula", (Lean.toJson f).compress),
    ("data-math-fragments", (navigationData f).compress)]
  let attrs := match context with
    | some j => attrs.push ("data-math-context", j.compress)
    | none => attrs
  .tag wrapper attrs (formulaContent f)

end LeanPrintVerso.Html
