import LeanPrint.Mathematics
import Mathlib.Tactic.Finiteness
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Additional analysis notation

Present normalized averages, essential infima, restricted measures and
extended-real operations without discarding their domains or conventions.
The `toReal` conversion is implicit only when a checked finiteness proof
certifies that it preserves the value; at infinity it remains explicit.
-/

open Lean Meta LeanTeX LeanPrint

namespace MathPresentation

latex_pp_const_rule EReal := pure <| atom "[-\\infty,\\infty]"

/-- Cheap proof construction for the common algebraic closure rules. This
reuses the same Mathlib theorems as `finiteness`; the general tactic remains the
fallback. Every successful path is checked by the kernel below. -/
private partial def directFiniteProof (x top : Expr) (fuel : Nat := 16) : MetaM (Option Expr) := do
  if fuel == 0 then return none
  let x := x.consumeMData
  if let .fvar id := x then
    if let some value := (← id.getDecl).value? then
      return ← directFiniteProof value top (fuel - 1)
  let strip := fun (e : Expr) => e.replace fun e => if e.isMData then some e.consumeMData else none
  let comparable := strip x
  for decl in (← getLCtx) do
    let t := decl.type.consumeMData
    let args := t.getAppArgs
    if args.size < 2 then continue
    if !(t.getAppFn.isConstOf ``Ne || t.getAppFn.isConstOf ``LT.lt) then continue
    unless strip args.back! == strip top do continue
    -- Do not unfold an unrelated eLpNorm/integral just to discover a mismatch.
    unless strip args[args.size - 2]! == comparable do continue
    if t.getAppFn.isConstOf ``Ne then return some decl.toExpr
    return some (← mkAppM ``ne_of_lt #[decl.toExpr])
  let args := x.getAppArgs
  if x.getAppFn.isConstOf ``ENNReal.ofReal then
    return some (← mkAppOptM ``ENNReal.ofReal_ne_top #[some args.back!])
  if x.getAppFn.isConstOf ``ENNReal.ofNNReal then
    return some (← mkAppOptM ``ENNReal.coe_ne_top #[some args.back!])
  if args.size ≥ 2 && (x.getAppFn.isConstOf ``HMul.hMul || x.getAppFn.isConstOf ``HAdd.hAdd) then
    let a := args[args.size - 2]!
    let b := args.back!
    let some ha ← directFiniteProof a top (fuel - 1) | return none
    let some hb ← directFiniteProof b top (fuel - 1) | return none
    if x.getAppFn.isConstOf ``HMul.hMul then
      return some (← mkAppM ``ENNReal.mul_ne_top #[ha, hb])
    let iff ← mkAppOptM ``ENNReal.add_ne_top #[some a, some b]
    return some (← mkAppM ``Iff.mpr #[iff, ← mkAppM ``And.intro #[ha, hb]])
  return none

/-- Omit the extended-real conversion only after constructing and kernel-checking
its round-trip equality. Try direct certificates first, then Mathlib's extensible
finiteness rules; failure leaves the explicit conversion visible. -/
private def finiteConversion (x : Expr) : MetaM Bool := withoutModifyingState do
  try
    withOptions (fun o => maxHeartbeats.set o 10000) <| withCurrHeartbeats do
      let top ← mkAppOptM ``Top.top #[some (← inferType x), none]
      let fast ← try directFiniteProof x top catch _ => pure none
      let proof ← match fast with
        | some proof => pure proof
        | none => do
          let target ← mkAppM ``Ne #[x, top]
          let goal ← mkFreshExprMVar target
          let (remaining, _) ← Lean.Elab.Term.TermElabM.run <|
            Lean.Elab.Tactic.run goal.mvarId! do
              Lean.Elab.Tactic.evalTactic (← `(tactic| finiteness))
          unless remaining.isEmpty do failure
          instantiateMVars goal
      if proof.hasMVar || proof.hasSorry then return false
      let roundTrip ← mkAppM ``ENNReal.ofReal_toReal #[proof]
      checkWithKernel roundTrip
      return true
  catch _ => return false

/-- Analysis operations retain their measure, domain and scalar field.
The `avg` binder denotes the normalized integral with respect to its measure. -/
@[latex_pp_app any] def analysisExtrasApp : LatexAppPrinter := fun f raw ks => do
  let a ← explicitArgs raw ks
  let .const n _ := f | failure
  match n, a with
  | ``ContDiffOn, #[scalar, order, g, u] =>
    return rowTex tex!"{← textOf g}\\in C^\{{← textOf order}}_\{{← textOf scalar}}({← textOf u})"
  | ``ENNReal.rpow, #[x, r] => return (← latexPP x).toAtom.sup (← latexPP r)
  | ``ENNReal.toReal, #[x] =>
    if ← finiteConversion x then return ← latexPP x
    return applied (atom "\\operatorname{toReal}") (← latexPP x)
  | ``EReal.toReal, #[x] =>
    return applied (atom "\\operatorname{toReal}") (← latexPP x)
  | ``Measurable, #[g] => return rowTex tex!"{← textOf g}\\text\{ is measurable}"
  | ``MeasureTheory.Measure.restrict, #[mu, u] =>
    return atomTex tex!"\\left.{← textOf mu}\\right|_\{{← textOf u}}"
  | ``MeasureTheory.Measure.prod, #[mu, nu] =>
    return (← latexPP mu).protectRight 70 ++ LatexData.nonAssocOp " \\otimes " 70 ++
      (← latexPP nu).protectLeft 70
  | ``Dist.dist, #[x, y] =>
    let nonAmbient ← nonAmbientPresentationInstances raw ks
    if !nonAmbient.isEmpty then
      return ← nonAmbientOperation "\\operatorname{dist}" #[x, y]
    return applied (atom "\\operatorname{dist}")
      (LatexData.intercalate "," #[← latexPP x, ← latexPP y])
  | ``EDist.edist, #[x, y] =>
    let nonAmbient ← nonAmbientPresentationInstances raw ks
    if !nonAmbient.isEmpty then
      return ← nonAmbientOperation "d_{\\mathrm{ext}}" #[x, y]
    return applied (atom "d_{\\mathrm{ext}}")
      (LatexData.intercalate "," #[← latexPP x, ← latexPP y])
  | ``Metric.ediam, #[s] =>
    let nonAmbient ← nonAmbientPresentationInstances raw ks
    if !nonAmbient.isEmpty then
      return ← nonAmbientOperation "\\operatorname{diam}" #[s]
    return applied (atom "\\operatorname{diam}") (← latexPP s)
  | ``iteratedFDeriv, #[scalar, order, g] =>
    let op := ((atom "D").sub (← latexPP scalar)).sup (← latexPP order)
    return applied op (← latexPP g)
  | ``iteratedFDeriv, #[scalar, order, g, x] =>
    let op := ((atom "D").sub (← latexPP scalar)).sup (← latexPP order)
    return applied (applied op (← latexPP g)) (← latexPP x)
  | ``PosPart.posPart, #[g] => return (← latexPP g).toAtom.sup (atom "+")
  | ``gradient, #[g] =>
    return atom "\\nabla " ++ (← latexPP g).protectLeft funAppBP
  | ``MeasureTheory.average, #[mu, g] =>
    let domain ← ambientDomain mu
    withBindingBodyUnusedName' g `x fun name body => do
      return .Row tex!"\\operatorname*\{avg}_\{{← renderBinderName name}\\in {domain.render.1}} \\Bigl[{← textOf body}\\Bigr]"
        (.NonAssoc 65) (.NonAssoc 65) 2
  | ``essInf, #[g, mu] =>
    let domain ← ambientDomain mu
    withBindingBodyUnusedName' g `x fun name body => do
      let pp ← latexPP body
      return .Row tex!"\\operatorname*\{ess\\,inf}_\{{← renderBinderName name}\\in {domain.render.1}} {← limitOperand body}"
        (.NonAssoc 65) (.NonAssoc 65) (max 1 pp.render.2)
  | _, _ => failure

end MathPresentation
