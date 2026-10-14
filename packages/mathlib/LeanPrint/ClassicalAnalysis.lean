import LeanPrint.Mathematics
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Standard calculus and set notation, independent of any paper. Domains,
measures and derivative values remain explicit in the displayed assertions. -/

open Lean Meta LeanTeX LeanPrint

namespace MathPresentation

/-- Mathlib's function support is the nonzero locus, not its topological closure. -/
private def nonzeroLocus (g : Expr) : LatexPrinterM LatexData := do
  let lam ← ensureLam g (some `x)
  let name ← getUnusedName lam.bindingName! lam.bindingBody!
  withLocalDeclD name lam.bindingDomain! fun x => do
    let value ← latexPP (lam.bindingBody!.instantiate1 x)
    return atomTex ("\\{" ++ (← textOf x) ++ "\\mid " ++ value.render.1 ++ "\\ne0\\}")

private def withinDerivative (order : Option Expr) (g s x : Expr) : LatexPrinterM LatexData := do
  let mut operator := (atom "D").sub (← latexPP s)
  if let some order := order then operator := operator.sup (← latexPP order)
  return applied (operator ++ (← latexPP g).toAtom) (← latexPP x)

/-- Keep oriented endpoints and the specified measure; a differential closes the
integrand's scope, including sums, without turning it into a product factor. -/
private def orientedIntegral (g lo hi mu : Expr) : LatexPrinterM LatexData := do
  let lam ← ensureLam g (some `x)
  let name ← getUnusedName lam.bindingName! lam.bindingBody!
  withLocalDeclD name lam.bindingDomain! fun x => do
    let value ← latexPP (lam.bindingBody!.instantiate1 x)
    let body := if value.lbp.isSafe 66 && value.rbp.isSafe 66 then value.render.1
      else "\\bigl[" ++ value.render.1 ++ "\\bigr]"
    let differential ← if ← isLebesgue mu then pure tex!"\\,\\mathrm d{← textOf x}"
      else pure tex!"\\,\\mathrm d{(← latexPP mu).protectRight funAppBP |>.render.1}({← textOf x})"
    return .Row tex!"\\int_\{{← textOf lo}}^\{{← textOf hi}} {body}{differential}"
      .Infinity .Infinity 2

/-- Only use min/max if the supplied lattice is the one from a linear order. -/
private def linearLattice (type lattice : Expr) : MetaM Bool := withoutModifyingState do
  try
    let order ← synthInstance (← mkAppM ``LinearOrder #[type])
    let expected ← mkAppOptM ``LinearOrder.toLattice #[some type, some order]
    isDefEq lattice expected
  catch _ => return false

latex_pp_const_rule Complex := do
  guard ((← lookup ``Complex).isNone)
  pure <| atom "\\mathbb C"
latex_pp_const_rule Empty := do
  guard ((← lookup ``Empty).isNone)
  pure <| atom "\\varnothing"
latex_pp_const_rule Unit := do
  guard ((← lookup ``Unit).isNone)
  pure <| atom "\\{\\ast\\}"
latex_pp_const_rule Bool := do
  guard ((← lookup ``Bool).isNone)
  pure <| atom "\\{\\mathsf{false},\\mathsf{true}\\}"
latex_pp_const_rule Bool.false := do
  guard ((← lookup ``Bool.false).isNone)
  pure <| atom "\\mathsf{false}"
latex_pp_const_rule Bool.true := do
  guard ((← lookup ``Bool.true).isNone)
  pure <| atom "\\mathsf{true}"
latex_pp_const_rule Real.log := do
  guard ((← lookup ``Real.log).isNone)
  pure <| atom "\\log"
latex_pp_const_rule Real.cos := do
  guard ((← lookup ``Real.cos).isNone)
  pure <| atom "\\cos"
latex_pp_const_rule Real.sin := do
  guard ((← lookup ``Real.sin).isNone)
  pure <| atom "\\sin"
latex_pp_const_rule Real.Gamma := do
  guard ((← lookup ``Real.Gamma).isNone)
  pure <| atom "\\Gamma"
latex_pp_const_rule Matrix.det := do
  guard ((← lookup ``Matrix.det).isNone)
  pure <| atom "\\det"

/-- Emptiness is the conventional form of a negated existence assertion. -/
latex_pp_app_rules (const := Not)
  | _, #[p] => do
    let p := p.consumeMData
    guard (p.getAppFn.isConstOf ``Nonempty || p.getAppFn.isConstOf ``Set.Nonempty)
    let some s := p.getAppArgs.back? | failure
    return (← latexPP s).protectRight 50 ++ LatexData.nonAssocOp "= " 50 ++ atom "\\varnothing"

@[latex_pp_app any] def classicalAnalysisApp : LatexAppPrinter := fun f raw ks => do
  let .const n _ := f | failure
  if (← lookup n).isSome then failure
  let a ← explicitArgs raw ks
  match n, a with
  | ``Sum, #[s, t] =>
    return (← latexPP s).protectRight 65 ++ LatexData.nonAssocOp "\\sqcup " 65 ++
      (← latexPP t).protectLeft 65
  | ``Subtype, #[predicate] =>
    let lam ← ensureLam predicate (some `x)
    let name ← getUnusedName lam.bindingName! lam.bindingBody!
    withLocalDeclD name lam.bindingDomain! fun x => do
      return atomTex ("\\{" ++ (← textOf x) ++ "\\in " ++ (← textOf lam.bindingDomain!) ++
        "\\mid " ++ (← textOf (lam.bindingBody!.instantiate1 x)) ++ "\\}")
  | ``Set.Ici, #[x] =>
    let nonAmbient ← nonAmbientPresentationInstances raw ks
    if !nonAmbient.isEmpty then
      return ← nonAmbientOperation "\\operatorname{Ici}" #[x]
    return atomTex tex!"[{← textOf x},\\infty)"
  | ``Set.Iic, #[x] =>
    let nonAmbient ← nonAmbientPresentationInstances raw ks
    if !nonAmbient.isEmpty then
      return ← nonAmbientOperation "\\operatorname{Iic}" #[x]
    return atomTex tex!"(-\\infty,{← textOf x}]"
  | ``Set.uIcc, #[x, y] =>
    let nonAmbient ← nonAmbientPresentationInstances raw ks
    if !nonAmbient.isEmpty then
      return ← nonAmbientOperation "\\operatorname{uIcc}" #[x, y]
    if ← linearLattice raw[0]! raw[1]! then
      return atomTex tex!"[\\min({← textOf x},{← textOf y}),\\max({← textOf x},{← textOf y})]"
    return atomTex ("[\\inf\\{" ++ (← textOf x) ++ "," ++ (← textOf y) ++ "\\},\\sup\\{" ++
      (← textOf x) ++ "," ++ (← textOf y) ++ "\\}]")
  | ``Union.union, #[s, t] =>
    return (← latexPP s).protectRight 65 ++ LatexData.nonAssocOp "\\cup " 65 ++
      (← latexPP t).protectLeft 65
  | ``Function.support, #[g] => nonzeroLocus g
  | ``ContinuousOn, #[g, s] => return rowTex tex!"{← textOf g}\\text\{ is continuous on }{← textOf s}"
  | ``DifferentiableAt, #[k, g, x] =>
    return rowTex tex!"{← textOf g}\\text\{ is differentiable over }{← textOf k}\\text\{ at }{← textOf x}"
  | ``ContDiffAt, #[k, m, g, x] =>
    return rowTex tex!"{← textOf g}\\text\{ is }C^\{{← textOf m}}_\{{← textOf k}}\\text\{ at }{← textOf x}"
  | ``AnalyticOnNhd, #[k, g, s] =>
    return rowTex tex!"{← textOf g}\\text\{ is analytic over }{← textOf k}\\text\{ near }{← textOf s}"
  | ``Function.Periodic, #[g, p] => return rowTex tex!"{← textOf g}\\text\{ is }{← textOf p}\\text\{-periodic}"
  | ``Set.EqOn, #[g, h, s] => return rowTex tex!"{← textOf g}={← textOf h}\\text\{ on }{← textOf s}"
  | ``Function.Injective, #[g] => return rowTex tex!"{← textOf g}\\text\{ is injective}"
  | ``Set.Finite, #[s] => return rowTex tex!"{← textOf s}\\text\{ is finite}"
  -- Natural-valued cardinality is zero on infinite sets/types.
  | ``Set.ncard, #[s] | ``Nat.card, #[s] =>
    return applied (atom "\\operatorname{card}_0") (← latexPP s)
  | ``Nonempty, #[s] => return rowTex tex!"{← textOf s}\\ne\\varnothing"
  | ``FiniteDimensional, #[k, e] => return rowTex tex!"\\dim_\{{← textOf k}} {← textOf e}<\\infty"
  | ``ProperSpace, #[e] => return rowTex tex!"\\text\{Closed balls in }{← textOf e}\\text\{ are compact}"
  | ``Fintype, #[e] =>
    return atomTex ("\\{\\text{finite enumerations of }" ++ (← textOf e) ++ "\\}")
  | ``Bornology.IsBounded, #[s] => return rowTex tex!"{← textOf s}\\text\{ is bounded}"
  | ``HasDerivAt, #[g, v, x] =>
    return rowTex tex!"{← textOf g}\\text\{ has derivative }\\allowbreak\\;{← textOf v}\\text\{ over }{← textOf raw[0]!}\\text\{ at }{← textOf x}"
  | ``HasFDerivAt, #[g, v, x] =>
    return rowTex tex!"{← textOf g}\\text\{ has Fr\\'echet derivative }{← textOf v}\\text\{ over }{← textOf raw[0]!}\\text\{ at }{← textOf x}"
  | ``iteratedDeriv, #[m, g, x] =>
    return applied ((atom "D").sup (← latexPP m) ++ (← latexPP g).toAtom) (← latexPP x)
  | ``iteratedDerivWithin, #[m, g, s, x] => withinDerivative (some m) g s x
  | ``derivWithin, #[g, s, x] => withinDerivative none g s x
  | ``intervalIntegral, #[g, lo, hi, mu] => orientedIntegral g lo hi mu
  | ``IntervalIntegrable, #[g, mu, lo, hi] =>
    let measure ← if ← isLebesgue mu then pure ("" : Tex) else pure tex!"\\text\{ with respect to }{← textOf mu}"
    return rowTex tex!"{← textOf g}\\text\{ is integrable on }(\\min({← textOf lo},{← textOf hi}),\\max({← textOf lo},{← textOf hi})]{measure}"
  | _, _ => failure

end MathPresentation
