import LeanPrint.ClassicalAnalysis
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Topology.UniformSpace.UniformConvergence

/-! Set operations and local analytic assertions. Restricted domains, scalar
fields, and limiting filters remain part of each displayed expression. -/

open Lean Meta LeanTeX LeanPrint

namespace MathPresentation

private def indexedUnion (family : Expr) : LatexPrinterM LatexData := do
  let lam ← ensureLam family (some `i)
  let name ← getUnusedName lam.bindingName! lam.bindingBody!
  withLocalDeclD name lam.bindingDomain! fun i => do
    let body ← latexPP (lam.bindingBody!.instantiate1 i)
    return rowTex tex!"\\bigcup_\{{← textOf i}\\in {← textOf lam.bindingDomain!}} {body.toAtom.render.1}"

private def reconstructibleInstance (arg : Expr) : MetaM Bool := withoutModifyingState do
  try isDefEq arg (← synthInstance (← inferType arg))
  catch _ => return false

@[latex_pp_app any] def analysisRelationsApp : LatexAppPrinter := fun f raw ks => do
  let .const name _ := f | failure
  if (← lookup name).isSome then failure
  let args ← explicitArgs raw ks
  match name, args with
  | ``Asymptotics.IsBigO, #[l, g, h] =>
    -- The filter is part of the assertion. Noncanonical norms must not be
    -- silently replaced by the ambient spaces' usual norms.
    for arg in raw, kind in ks do
      if kind.bInfo.isInstImplicit && !(← isProof arg) then
        guard (← reconstructibleInstance arg)
    return (← latexPP g).protectRight 50 ++ LatexData.nonAssocOp " = " 50 ++
      applied ((atom "O").sub (← latexPP l)) (← latexPP h)
  | ``Set.image, #[g, s] =>
    return atomTex tex!"{(← latexPP g).toAtom.render.1}[{← textOf s}]"
  | ``Set.preimage, #[g, s] =>
    return atomTex tex!"{(← latexPP g).toAtom.sup (atom "-1") |>.render.1}[{← textOf s}]"
  | ``Set.image, #[_] | ``Set.preimage, #[_] =>
    latexPP (← etaExpand (mkAppN f raw))
  | ``Set.iUnion, #[family] => indexedUnion family
  | ``Set.range, #[g] => return applied (atom "\\operatorname{range}") (← latexPP g)
  | ``Set.Nonempty, #[s] => return rowTex tex!"{← textOf s}\\ne\\varnothing"
  | ``Disjoint, #[s, t] =>
    return rowTex tex!"{← textOf s}\\text\{ and }{← textOf t}\\text\{ are disjoint}"
  | ``Monotone, #[g] => return rowTex tex!"{← textOf g}\\text\{ is monotone}"
  | ``ContinuousAt, #[g, x] =>
    return rowTex tex!"{← textOf g}\\text\{ is continuous at }{← textOf x}"
  | ``DifferentiableOn, #[k, g, s] =>
    return rowTex tex!"{← textOf g}\\text\{ is differentiable over }{← textOf k}\\text\{ on }{← textOf s}"
  | ``HasDerivWithinAt, #[g, value, s, x] =>
    return rowTex tex!"{← textOf g}\\text\{ has derivative }{← textOf value}\\text\{ over }{← textOf raw[0]!}\\text\{ at }{← textOf x}\\text\{ within }{← textOf s}"
  | ``iteratedFDerivWithin, #[k, order, g, s, x] =>
    let operator := (atom "D").sup (← latexPP order) |>.sub
      (rowTex tex!"{← textOf k};{← textOf s}")
    return applied (operator ++ (← latexPP g).toAtom) (← latexPP x)
  | ``iteratedFDerivWithin, _ =>
    guard (args.size < 5)
    latexPP (← etaExpand (mkAppN f raw))
  | ``Convex, #[k, s] => return rowTex tex!"{← textOf s}\\text\{ is convex over }{← textOf k}"
  | ``Filter.EventuallyEq, #[p, g, h] =>
    return rowTex tex!"{← textOf g}={← textOf h}\\text\{ eventually along }{← textOf p}"
  | ``TendstoUniformly, #[family, g, p] =>
    -- Uniformity on the whole actual domain, not merely on compact subsets.
    for arg in raw, kind in ks do
      if kind.bInfo.isInstImplicit && !(← isProof arg) then
        guard (← reconstructibleInstance arg)
    let functionType ← whnf (← inferType g)
    let .forallE _ domain _ _ := functionType | failure
    return rowTex tex!"{(← latexPP family).toAtom.render.1}\\longrightarrow {(← latexPP g).toAtom.render.1}\\text\{ uniformly on }{← textOf domain}\\text\{ along }{← textOf p}"
  | ``TendstoUniformlyOn, #[family, g, p, s] =>
    return rowTex tex!"{← textOf family}\\longrightarrow {← textOf g}\\text\{ uniformly on }{← textOf s}\\text\{ along }{← textOf p}"
  | ``TendstoLocallyUniformly, #[family, g, p] =>
    return rowTex tex!"{← textOf family}\\longrightarrow {← textOf g}\\text\{ locally uniformly along }{← textOf p}"
  | _, _ => failure

end MathPresentation
