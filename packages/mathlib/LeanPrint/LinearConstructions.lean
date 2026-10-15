import LeanPrint.AnalysisRelations
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-! Standard finite vectors and constructions on continuous linear maps.
Constructor symbols retain their scalar and space parameters. Product maps and
pairing maps are distinguished. A map's totalized inverse is distinguished from
the inverse of an equivalence: the former returns zero when not invertible. -/

open Lean Meta LeanTeX LeanPrint

namespace MathPresentation

private partial def vectorEntries? (e : Expr) : Option (Array Expr) := do
  let e := e.consumeMData
  let args := e.getAppArgs
  if e.getAppFn.isConstOf ``Matrix.vecEmpty && args.size == 1 then return #[]
  guard (e.getAppFn.isConstOf ``Matrix.vecCons && args.size == 4)
  return #[args[2]!] ++ (← vectorEntries? args[3]!)

private def typedMap (symbol : String) (scalar domain : Expr) : LatexPrinterM LatexData := do
  return (atom symbol).sub (rowTex tex!"{← textOf domain};{← textOf scalar}")

latex_pp_const_rule Complex.I := do
  guard ((← lookup ``Complex.I).isNone)
  pure <| atom "\\mathrm i"

@[latex_pp_app any] def linearConstructionsApp : LatexAppPrinter := fun f raw kinds => do
  let expression := mkAppN f raw
  if let some entries := vectorEntries? expression then
    -- A finite vector is an ordered tuple. Each coordinate boundary is a
    -- legitimate mathematical break point when the tuple exceeds page width.
    return (LatexData.intercalate ",\\allowbreak " (← entries.mapM latexPP)).parens
  let .const name _ := f | failure
  if (← lookup name).isSome then failure
  let args ← explicitArgs raw kinds
  match name, args with
  | ``MeasureTheory.IsFiniteMeasure, #[mu] =>
    let measureType ← whnf (← inferType mu)
    let domain := measureType.getAppArgs[0]!
    return rowTex tex!"{← textOf mu}({← textOf domain}) < \\infty"
  | ``ContinuousLinearMap.IsInvertible, #[g] =>
    return rowTex ((← textOf g) ++ "\\text{ is continuously invertible}")
  | ``ContinuousLinearMap.inverse, #[g] =>
    return applied (atom "\\operatorname{inv}_{\\mathrm{or}\\,0}")
      (← applicationArguments #[g])
  | ``ContinuousMultilinearMap.curry0, #[g] =>
    return applied (← latexPP g) (atom "()")
  | ``ContinuousMultilinearMap.curryLeft, #[g] =>
    return applied (atom "\\operatorname{curry}_1") (← applicationArguments #[g])
  | ``MeasureTheory.IntegrableOn, #[g, s, mu] =>
    let measure ← if ← isLebesgue mu then pure ("" : Tex) else
      pure ("\\text{ with respect to }" ++ (← textOf mu))
    return rowTex tex!"{← textOf g}\\text\{ is integrable on }{← textOf s}{measure}"
  | ``MeasureTheory.IntegrableOn, _ =>
    guard (args.size < 3)
    latexPP (← etaExpand expression)
  | ``ContinuousLinearEquiv.symm, #[equiv] =>
    return (← latexPP equiv).toAtom.sup (atom "-1")
  | ``RingHom.id, #[scalar] => return (atom "\\operatorname{id}").sub (← latexPP scalar)
  | ``ContinuousMultilinearMap.compContinuousLinearMap, #[g, family] =>
    let index := raw[1]!
    let domains := raw[2]!
    withLocalDeclD `i index fun i => do
      let domain ← mkForallFVars #[i] (mkApp domains i)
      withLocalDeclD `v domain fun v => do
        let map := mkApp family i
        let value := mkApp v i
        let appliedMap ← mkAppM ``DFunLike.coe #[map, value]
        let argument ← mkLambdaFVars #[i] appliedMap
        let output ← mkAppM ``DFunLike.coe #[g, argument]
        latexPP (← mkLambdaFVars #[v] output)
  | ``ContinuousLinearMap.inl, #[scalar, left, right] =>
    let product ← mkAppM ``Prod #[left, right]
    typedMap "{\\iota_1}" scalar product
  | ``ContinuousLinearMap.id, #[scalar, domain] => typedMap "\\operatorname{id}" scalar domain
  | ``ContinuousLinearMap.fst, #[scalar, left, right]
  | ``ContinuousLinearMap.snd, #[scalar, left, right] =>
    let product ← mkAppM ``Prod #[left, right]
    let symbol := if name == ``ContinuousLinearMap.fst then "\\pi_1" else "\\pi_2"
    -- Group the indexed symbol before attaching the typed-map subscript.
    typedMap ("{" ++ symbol ++ "}") scalar product
  | ``ContinuousLinearMap.prod, #[g, h] =>
    return applied (atom "\\operatorname{pair}") (← applicationArguments #[g, h])
  | ``ContinuousLinearMap.prodMap, #[g, h] | ``ContinuousLinearEquiv.prodCongr, #[g, h] =>
    return (← latexPP g).protectRight 70 ++ LatexData.nonAssocOp "\\times " 70 ++
      (← latexPP h).protectLeft 70
  | ``ContinuousLinearEquiv, #[sigma, domain, target] =>
    -- Scalars and inverse homomorphism are implicit in this declaration.
    let k := raw[0]!
    let inverseSigma := raw[5]!
    guard ((← recordTypeArguments raw kinds) == #[k, raw[1]!, sigma, inverseSigma, domain, target])
    guard (sigma.getAppFn.isConstOf ``RingHom.id && inverseSigma.getAppFn.isConstOf ``RingHom.id)
    guard (← isDefEq k raw[1]!)
    return rowTex tex!"{← textOf domain}\\simeq^\{\\mathrm\{cont}}_\{{← textOf k}}{← textOf target}"
  | ``FormalMultilinearSeries, #[scalar, domain, target] =>
    return atomTex tex!"\\prod_\{n\\in\\mathbb N}\\mathcal L^n_\{{← textOf scalar}}({← textOf domain};{← textOf target})"
  | ``WithLp, #[p, space] =>
    let .forallE _ index scalar _ := space.consumeMData | failure
    guard (!scalar.hasLooseBVars)
    let some #[dimension] := cargs? index ``Fin | failure
    return atomTex tex!"\\ell^\{{← textOf p}}([{← textOf dimension}];{← textOf scalar})"
  | _, _ => failure

end MathPresentation
