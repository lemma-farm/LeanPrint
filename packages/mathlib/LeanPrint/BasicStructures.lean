import LeanPrint.LinearConstructions
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Topology.LocallyFinite
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-! Elementary containers, filters and operations used in analysis statements.
Lists retain their order and multiplicity; natural ceilings retain truncation at
zero; filter quantifiers keep the actual filter rather than imply a limit. -/

open Lean Meta LeanTeX LeanPrint

namespace MathPresentation

print_convention r"\sum^{\mathrm{fin}}" :=
  "The notation $\\sum^{\\mathrm{fin}}_{i\\in I}a_i$ denotes the sum of a finitely supported family. Its value is zero when the family does not have finite support."

private def ordinaryApplication (symbol : String) (args : Array Expr) : LatexPrinterM LatexData := do
  if args.isEmpty then return atom symbol
  return applied (atom symbol) (← applicationArguments args)

/-- Lists preserve order and repeated elements, unlike finite sets. -/
private partial def listLiteral? (e : Expr) : Option (Array Expr) := do
  let e := e.consumeMData
  if e.getAppFn.isConstOf ``List.nil then return #[]
  let some args := cargs? e ``List.cons | none
  guard (args.size == 3)
  return #[args[1]!] ++ (← listLiteral? args[2]!)

/-- Recognize only the standard finite-set constructors. A separately supplied
Insert or Singleton operation must not be rendered as a literal set. -/
private partial def finsetLiteral? (e : Expr) : MetaM (Option (Array Expr)) := do
  let e := e.consumeMData
  let args := e.getAppArgs
  if e.getAppFn.isConstOf ``Singleton.singleton && args.size == 4 then
    let canonical ← mkAppOptM ``Finset.instSingleton #[some args[0]!]
    unless ← withoutModifyingState <| isDefEq args[2]! canonical do return none
    return some #[args[3]!]
  if e.getAppFn.isConstOf ``Insert.insert && args.size == 5 then
    let inst := args[2]!.consumeMData
    unless inst.getAppFn.isConstOf ``Finset.instInsert do return none
    let some tail ← finsetLiteral? args[4]! | return none
    return some (#[args[3]!] ++ tail)
  return none

private def ambientInstance (arg : Expr) : MetaM Bool :=
  ambientPresentationInstance arg

/-- The normalized interval Fourier coefficient, using the exact convention in
`fourierCoeffOn_eq_integral` and `fourier_coe_apply`: period b-a, phase n*x
(no translation by a), Lebesgue measure, and complex scalar action. -/
private def intervalFourierCoefficient (raw : Array Expr) : LatexPrinterM LatexData := do
  guard (raw.size == 8)
  guard (← ambientInstance raw[1]!)
  guard (← ambientInstance raw[2]!)
  let a := (← latexPP raw[3]!).toAtom.render.1
  let b := (← latexPP raw[4]!).toAtom.render.1
  let frequency ← latexPP raw[7]!
  let g ← ensureLam raw[6]! (some `x)
  withBindingBodyUnusedName' g `x fun name body => do
    let x ← renderBinderName name
    return atomTex ("\\frac{1}{" ++ b ++ " - " ++ a ++ "}\\int_{" ++ a ++ "}^{" ++ b ++
      "}\\exp\\!\\left(\\frac{-2\\pi\\mathrm{i}\\," ++ frequency.toAtom.render.1 ++ "\\," ++ x ++
      "}{" ++ b ++ " - " ++ a ++ "}\\right)\\mathbin{\\cdot}" ++
      (← latexPP body).toAtom.render.1 ++ "\\,d" ++ x)

private def eventuallyPresentation (predicate filter : Expr) : LatexPrinterM LatexData := do
  let lam ← ensureLam predicate (some `x)
  withBindingBodyUnusedName' lam `x fun name body => do
    return rowTex tex!"\\forall^\{{← textOf filter}} {← renderBinderName name}\\in {← textOf lam.bindingDomain!},\\;{(← latexPP body).toAtom.render.1}"

latex_pp_const_rule Complex.exp := do
  guard ((← LeanPrint.lookup ``Complex.exp).isNone)
  pure <| atom "\\exp_{\\mathbb C}"
latex_pp_const_rule Complex.log := do
  guard ((← LeanPrint.lookup ``Complex.log).isNone)
  pure <| atom "\\log_{\\mathbb C}"

latex_pp_const_rule id := pure <| atom "\\operatorname{id}"
latex_pp_app_rules (const := id)
  | _, #[domain] => return (atom "\\operatorname{id}").sub (← latexPP domain)
  | _, #[_, x] => latexPP x

latex_pp_const_rule Complex.ofRealCLM := pure <| atom "\\iota_{\\mathbb R\\hookrightarrow\\mathbb C}"

latex_pp_const_rule Complex.ofReal := do
  guard ((← LeanPrint.lookup ``Complex.ofReal).isNone)
  pure <| atom "\\iota_{\\mathbb R\\hookrightarrow\\mathbb C}"

@[latex_pp_app any] def basicStructuresApp : LatexAppPrinter := fun f raw kinds => do
  let .const name _ := f | failure
  guard ((← LeanPrint.lookup name).isNone)
  let args ← explicitArgs raw kinds
  if name == ``HEq && raw.size == 4 then
    return rowTex tex!"({← textOf raw[1]!}:{← textOf raw[0]!})\\text\{ is heterogeneously equal to }({← textOf raw[3]!}:{← textOf raw[2]!})"
  if [``BddAbove, ``BddBelow, ``IsClosed, ``Set.indicator].contains name then
    for arg in raw, kind in kinds do
      if kind.bInfo.isInstImplicit && !(← isProof arg) then
        guard (← ambientInstance arg)
  if name == ``Set.indicator then
    if args.size < 3 then return ← latexPP (← etaExpand (mkAppN f raw))
    guard (args.size == 3)
    let value ← latexPP (mkApp args[1]! args[2]!).headBeta
    let point ← textOf args[2]!
    return atomTex ("\\begin{cases}" ++ value.render.1 ++ "&\\text{if }" ++ point ++
      "\\in " ++ (← textOf args[0]!) ++ "\\\\0&\\text{otherwise}\\end{cases}")
  if name == ``BoundedContinuousFunction then
    guard (args.size == 2)
    for arg in raw, kind in kinds do
      if kind.bInfo.isInstImplicit then guard (← ambientInstance arg)
    return atomTex tex!"C_b\\!\\left({← textOf args[0]!};{← textOf args[1]!}\\right)"
  if name == ``Pi.single then
    if raw.size < 7 then return ← latexPP (← etaExpand (mkAppN f raw))
    guard (raw.size == 7)
    -- The zero section may be dependent; retain its actual selected zero.
    guard (← ambientInstance (mkApp raw[2]! raw[6]!).headBeta)
    return atomTex ("\\begin{cases}" ++ (← textOf raw[5]!) ++ "&\\text{if }" ++
      (← textOf raw[6]!) ++ "=" ++ (← textOf raw[4]!) ++ "\\\\" ++
      "0&\\text{otherwise}\\end{cases}")
  if name == ``fourierCoeffOn then
    if raw.size < 8 then return ← latexPP (← etaExpand (mkAppN f raw))
    return ← intervalFourierCoefficient raw
  if name == ``Finset.HasAntidiagonal.antidiagonal then
    if raw.size < 4 then return ← latexPP (← etaExpand (mkAppN f raw))
    guard (raw.size == 4 && (← ambientInstance raw[1]!))
    let iname ← getUnusedName `i (mkAppN f raw)
    return ← withLocalDeclD iname raw[0]! fun i => do
      let jname ← getUnusedName `j (mkAppN f raw)
      withLocalDeclD jname raw[0]! fun j => do
        let it ← textOf i
        let jt ← textOf j
        return atomTex ("\\{(" ++ it ++ "," ++ jt ++ ")\\in " ++
          (← latexPP raw[0]!).toAtom.render.1 ++ "^2\\mid " ++ it ++ "+" ++ jt ++ "=" ++ (← textOf raw[3]!) ++ "\\}")
  if name == ``Insert.insert then
    if let some values ← finsetLiteral? (mkAppN f raw) then
      return atomTex ("\\{" ++ Tex.intercalate "," (← values.mapM textOf) ++ "\\}")
  if name == ``List.nil || name == ``List.cons then
    if let some values := listLiteral? (mkAppN f raw) then
      return atomTex ("[" ++ Tex.intercalate "," (← values.mapM textOf) ++ "]")
  -- Let the established almost-everywhere and iterated-derivative rules win.
  if name == ``Filter.Eventually && args.size == 2 then
    guard ((lastArg? args[1]! ``MeasureTheory.ae).isNone)
  if name == ``Nat.iterate && !args.isEmpty then
    guard (!args[0]!.getAppFn.isConstOf ``deriv)
  match name, args with
  | ``ExistsUnique, #[predicate] =>
    let lam ← ensureLam predicate (some `x)
    withBindingBodyUnusedName' lam `x fun name body => do
      return rowTex tex!"\\exists! {← renderBinderName name}\\in {← textOf lam.bindingDomain!},\\;{← textOf body}"
  | ``HAppend.hAppend, #[xs, ys] =>
    guard ((← whnf (← inferType xs)).getAppFn.isConstOf ``List)
    let canonical ← mkAppM ``List.append #[xs, ys]
    guard (← (withoutModifyingState (isDefEq (mkAppN f raw) canonical) : MetaM Bool))
    return (← latexPP xs).protectRight 65 ++ LatexData.nonAssocOp "\\mathbin{\\smallfrown}" 65 ++
      (← latexPP ys).protectLeft 65
  | ``List.cons, #[head, tail] =>
    return rowTex ((← latexPP head).toAtom.render.1 ++ "\\mathbin{::}" ++ (← latexPP tail).toAtom.render.1)
  | ``IsClosed, #[s] => return rowTex tex!"{← textOf s}\\text\{ is closed}"
  | ``BddAbove, #[s] => return rowTex tex!"{← textOf s}\\text\{ is bounded above}"
  | ``BddBelow, #[s] => return rowTex tex!"{← textOf s}\\text\{ is bounded below}"
  | ``Function.Even, #[g] => return rowTex tex!"{← textOf g}\\text\{ is even}"
  | ``Set.InjOn, #[g, s] => return rowTex tex!"{← textOf g}\\text\{ is injective on }{← textOf s}"
  | ``Decidable, #[p] => return rowTex tex!"{← textOf p}\\text\{ is decidable}"
  | ``Polynomial.eval, #[x, p] => return applied (← latexPP p) (← latexPP x)
  | ``ascPochhammer, #[scalar, n] =>
    -- This is a polynomial, not the value of a rising factorial at a point.
    return atomTex tex!"\\prod_\{0\\leq j<{← textOf n}}(X_\{{← textOf scalar}}+j)"
  | ``finsum, #[g] =>
    let lam ← ensureLam g (some `x)
    withBindingBodyUnusedName' lam `x fun name body => do
      let summand ← latexPP body
      -- The superscript names the total finite-support convention recorded
      -- by `print_convention`; expanding the condition for every occurrence
      -- makes large paper sums unreadable and defeats mathematical line breaks.
      return rowTex tex!"\\sum^\{\\mathrm\{fin}}_\{{← renderBinderName name}\\in {← textOf lam.bindingDomain!}}{summand.brackets.render.1}"
  | ``DFunLike.coe, #[conversion, g] =>
    guard (conversion.getAppFn.isConstOf ``LinearMap.toContinuousLinearMap)
    latexPP g
  | ``Min.min, _ => ordinaryApplication "\\min" args
  | ``Max.max, _ => ordinaryApplication "\\max" args
  | ``starRingEnd, #[scalar] =>
    if scalar.consumeMData.isConstOf ``Complex then return atom "\\operatorname{conj}"
    return (atom "\\operatorname{star}").sub (← latexPP scalar)
  | ``Function.update, #[g, index, value] =>
    return atomTex tex!"{(← latexPP g).toAtom.render.1}[{← textOf index}\\mapsto {← textOf value}]"
  | ``Function.update, #[g, index, value, x] =>
    let updated := atomTex tex!"{(← latexPP g).toAtom.render.1}[{← textOf index}\\mapsto {← textOf value}]"
    return applied updated (← latexPP x)
  | ``Nat.iterate, #[g, n] =>
    return (← latexPP g).toAtom.sup (rowTex tex!"\\circ {← textOf n}")
  | ``Nat.iterate, #[g, n, x] =>
    return applied ((← latexPP g).toAtom.sup (rowTex tex!"\\circ {← textOf n}")) (← latexPP x)
  | ``Nat.iterate, _ => ordinaryApplication "\\operatorname{iterate}" args
  | ``LocallyFinite, #[family] =>
    return rowTex tex!"{← textOf family}\\text\{ is locally finite}"
  | ``Filter.comap, #[g, filter] =>
    return applied (atom "\\operatorname{comap}") (← applicationArguments #[g, filter])
  | ``Filter.principal, #[s] =>
    return applied (atom "\\mathcal P") (← latexPP s)
  | ``Filter.Eventually, #[predicate, filter] => eventuallyPresentation predicate filter
  | ``Filter.Eventually, _ => ordinaryApplication "\\operatorname{Eventually}" args
  | ``Finset.range, #[n] =>
    return atomTex tex!"\\\{k\\in\\mathbb N:k<{← textOf n}\\}"
  | ``Finset.prod, #[s, g] => finiteSumPresentation "\\prod" s g
  | ``Finset.prod, _ => ordinaryApplication "\\operatorname{prod}" args
  | ``List, #[space] => return applied (atom "\\operatorname{List}") (← latexPP space)
  | ``Int.floor, #[x] => return atomTex tex!"\\lfloor {← textOf x}\\rfloor"
  | ``List.get, #[xs, i] => return (← latexPP xs).toAtom.sub (← latexPP i.consumeMData)
  | ``List.length, #[xs] => return atomTex tex!"\\operatorname\{length}({← textOf xs})"
  | ``List.map, _ => ordinaryApplication "\\operatorname{map}" args
  | ``List.replicate, _ => ordinaryApplication "\\operatorname{replicate}" args
  | ``List.prod, _ => ordinaryApplication "\\operatorname{prod}" args
  | ``Fin.castSucc, #[i] => latexPP i
  | ``NontriviallyNormedField, #[space] =>
    return rowTex tex!"{← textOf space}\\text\{ carries a nontrivially normed field structure}"
  | ``NormedRing, #[space] => return rowTex tex!"{← textOf space}\\text\{ carries a normed ring structure}"
  | ``CommRing, #[space] => return applied (atom "\\mathsf{CommRing}") (← latexPP space)
  | ``Field, #[space] => return applied (atom "\\mathsf{Field}") (← latexPP space)
  | ``Prod.fst, #[] => return atom "\\pi_1"
  | ``Prod.snd, #[] => return atom "\\pi_2"
  | ``ContinuousLinearMap.comp, #[g, h] | ``LinearMap.comp, #[g, h] =>
    return (← latexPP g).protectRight 70 ++ LatexData.nonAssocOp "\\circ " 70 ++
      (← latexPP h).protectLeft 70
  | ``AddSubgroup.zmultiples, #[g] => return atomTex tex!"\\mathbb Z\\,{(← latexPP g).toAtom.render.1}"
  | ``Norm.norm, #[] =>
    guard (raw.size >= 2)
    let given := raw[raw.size - 1]!
    let ambient ← ambientPresentationInstance given
    let canonical ← canonicalNormPresentationInstance ``Norm.norm raw[0]! given
    if !ambient || !canonical then
      let result := atom "\\operatorname{norm}"
      if ambient then return ← qualifyWithDictionary result given
      return result
    return atom "\\lVert\\cdot\\rVert"
  | ``Compl.compl, #[] => return atom "\\operatorname{compl}"
  | ``Compl.compl, #[x] =>
    return (← latexPP x).toAtom.sup (atom "\\mathrm c")
  | ``Insert.insert, _ => ordinaryApplication "\\operatorname{insert}" args
  | ``Singleton.singleton, #[x] => return atomTex tex!"\\\{{← textOf x}\\}"
  | ``SupSet.sSup, #[s] => return applied (atom "\\sup") (← latexPP s)
  | ``Int.natAbs, #[n] =>
    return (enclosed "\\lvert " "\\rvert" (← latexPP n)).sub (atom "\\mathbb N")
  | ``Nat.factorial, #[n] => return atomTex tex!"{(← latexPP n).toAtom.render.1}!"
  | ``Nat.choose, #[n, k] => return atomTex tex!"\\binom\{{← textOf n}}\{{← textOf k}}"
  | ``Nat.ceil, #[x] => return atomTex tex!"\\lceil {← textOf x}\\rceil_+"
  | ``Metric.closedBall, #[x, r] =>
    let nonAmbient ← nonAmbientPresentationInstances raw kinds
    if !nonAmbient.isEmpty then
      return ← nonAmbientOperation "\\operatorname{closedBall}" #[x, r]
    return applied (atom "\\overline B") (← applicationArguments #[x, r])
  | ``WithTop, #[space] => return rowTex tex!"{(← latexPP space).toAtom.render.1}\\sqcup\\\{\\top\\}"
  | _, _ => failure

end MathPresentation
