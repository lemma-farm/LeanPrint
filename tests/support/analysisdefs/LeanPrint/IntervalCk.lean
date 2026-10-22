import AnalysisDefs.Analysis.IntervalCk
import LeanPrint.Mathematics

/-!
# Closed-interval `C^k` spaces and norms

The differentiability order and Banach codomain are implicit in parts of the Lean
API, but remain mathematical parameters of the space and norm. Read them from
the full application rather than dropping them with proof and instance arguments.
The displayed norm is the maximum of the supremum norms of the within-interval
derivatives, as characterized by `IntervalCk.functionNorm_le_iff`.
-/

open Lean Meta LeanTeX LeanPrint

namespace MathPresentation

private def closedIntervalCkSpace (a b E k : Expr) : LatexPrinterM LatexData := do
  let domain := rowTex tex!"[{← textOf a},{← textOf b}];{← textOf E}"
  return applied ((atom "C").sup (← latexPP k)) domain

/-- The value map is the injective realization of a `C^k` element as a
continuous function. Follow only aliases explicitly marked for presentation expansion. -/
private def isClosedIntervalValue : Nat → Expr → MetaM Bool
  | 0, _ => return false
  | fuel + 1, e => do
    let e := e.consumeMData
    if e.getAppFn.isConstOf ``AnalysisDefs.Analysis.IntervalCk.value &&
        e.getAppArgs.size == 7 then return true
    let some expanded ← presentationExpansion? e | return false
    isClosedIntervalValue fuel expanded

@[latex_pp_app any] def intervalCkApp : LatexAppPrinter := fun f raw _ => do
  let .const name _ := f | failure
  if (← lookup name).isSome then failure
  match name, raw with
  | ``DFunLike.coe, #[_, _, _, inst, op, c] =>
    guard (← isClosedIntervalValue 8 op)
    let canonical ← synthInstance (← inferType inst)
    guard (← isDefEq inst canonical)
    latexPP c
  | ``AnalysisDefs.Analysis.IntervalCk.I, #[a, b, _] =>
    return atomTex tex!"[{← textOf a},{← textOf b}]"
  | ``AnalysisDefs.Analysis.IntervalCk.CK, #[a, b, _, E, _, _, k] =>
    closedIntervalCkSpace a b E k
  | ``AnalysisDefs.Analysis.IntervalCk.functionNorm, #[a, b, _, E, _, _, _, k, g, _] =>
    return (enclosed "\\lVert " "\\rVert" (← latexPP g)).sub
      (← closedIntervalCkSpace a b E k)
  | _, _ => failure

end MathPresentation
