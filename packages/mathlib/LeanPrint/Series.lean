import LeanPrint.Mathematics
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Algebra.BigOperators.Expect

open Lean Meta LeanTeX LeanPrint
namespace MathPresentation

latex_pp_const_rule ENat := pure <| atom "\\mathbb N\\cup\\{\\infty\\}"

/-- An averaged finite sum keeps exactly the original index domain and summand.
The empty-domain convention is inherited from the source operation. -/
private def finiteAverage (s g : Expr) : LatexPrinterM LatexData :=
  finiteSumPresentation "\\PrintAverageSum" s g

/-- Recognize the actual cardinality of this sum's domain, not just a denominator
which happens to have the same numerical value. No nonempty-set assumption is
introduced. Integer/floor division is deliberately excluded. -/
private def normalizedFiniteSum (numerator denominator : Expr) : LatexPrinterM LatexData := do
  let some sum := cargs? numerator.consumeMData ``Finset.sum | failure
  guard (sum.size ≥ 2)
  let s := sum[sum.size - 2]!
  let g := sum.back!
  let ty ← inferType numerator
  discard <| synthInstance (← mkAppM ``DivInvMonoid #[ty])
  let cast := denominator.consumeMData
  guard (cast.getAppFn.isConstOf ``Nat.cast || cast.getAppFn.isConstOf ``NatCast.natCast)
  let cardinality := cast.getAppArgs.back!.consumeMData
  if let some args := cargs? cardinality ``Finset.card then
    guard (← isDefEq args.back! s)
  else if let some args := cargs? cardinality ``Fintype.card then
    guard (s.consumeMData.getAppFn.isConstOf ``Finset.univ)
    let domain := (← whnf (← inferType g)).bindingDomain!
    guard (← isDefEq args[0]! domain)
  else failure
  finiteAverage s g

-- Division already has a constant-specific printer; register at that same
-- dispatch level so an exact average can precede the ordinary fraction fallback.
latex_pp_app_rules (const := HDiv.hDiv)
  | _, #[_, _, _, _, numerator, denominator] => normalizedFiniteSum numerator denominator

@[latex_pp_app any] def seriesAndFiniteSets : LatexAppPrinter := fun f raw ks => do
  let a ← explicitArgs raw ks
  let .const n _ := f | failure
  match n, a with
  | ``Finset.expect, #[s, g] => finiteAverage s g
  | ``Equiv.Perm, #[t] => return atomTex tex!"\\operatorname\{Sym}({← textOf t})"
  | ``Finset.sum, #[s, g] => finiteSumPresentation "\\sum" s g
  | ``Finset, #[t] => return atomTex tex!"\\mathcal P_\{\\mathrm\{fin}}({← textOf t})"
  | ``Finset.univ, #[] => latexPP raw[0]!
  | ``Fintype.card, #[t] => return atomTex tex!"\\#({← textOf t})"
  | ``Inter.inter, #[u,v] => return rowTex tex!"{← textOf u}\\cap {← textOf v}"
  | ``tsum, #[g, filter] =>
    unless filter.getAppFn.isConstOf ``SummationFilter.unconditional do failure
    let ty ← whnf (← inferType g)
    withBindingBodyUnusedName' g `k fun name body => do
      return .Row tex!"\\sum_\{{← renderBinderName name}\\in {← textOf ty.bindingDomain!}}\\Bigl[{← textOf body}\\Bigr]"
        (.NonAssoc 65) (.NonAssoc 65) 2
  | ``Nat.floor, #[x] => return atomTex tex!"\\lfloor {← textOf x}\\rfloor_+"
  | ``Fin.last, #[x] => latexPP x
  | ``ite, #[p, x, y] =>
    return atomTex tex!"\\begin\{cases}{← textOf x} & \\text\{if }{← textOf p}\\\\ {← textOf y} & \\text\{otherwise}\\end\{cases}"
  | _, _ => failure

/-- Render an objective and report whether it needs a tall layout. A powered
sum keeps its two-row layout, grouping and exponent. -/
private def variationalObjective (e : Expr) : LatexPrinterM (Tex × Bool) := do
  let power := (cargs? e ``ENNReal.rpow).orElse (fun _ => cargs? e ``HPow.hPow)
  if let some args := power then
    if args.size ≥ 2 then
      let base := args[args.size - 2]!
      if let some sum := cargs? base ``HAdd.hAdd then
        let left ← textOf sum[sum.size - 2]!
        let right ← textOf sum.back!
        let exponent ← textOf args.back!
        return ("\\left(\\begin{aligned}&" ++ left ++ "\\\\&{}+" ++ right ++
          "\\end{aligned}\\right)^{" ++ exponent ++ "}", true)
  let printed ← latexPP e
  let (tex, height) := printed.render
  let operand := if printed.lbp.isSafe 66 && printed.rbp.isSafe 66 then tex
    else "\\bigl[" ++ tex ++ "\\bigr]"
  return (operand, height ≥ 2)

private structure ExtremumBound where
  expr : Expr
  isProp : Bool
  domain : Tex
  tex : Tex
  deriving Inhabited

/-- Standard scalar inclusions can share the variable's domain annotation.
Arbitrary coercions and authored notation must keep their own objective. -/
private def isExtremumVariable (objective bound : Expr) : LatexPrinterM Bool := do
  if objective == bound then return true
  let .const name _ := objective.getAppFn | return false
  unless name == ``ENNReal.ofNNReal || name == ``NNReal.toReal do return false
  if (← lookup name).isSome || (← hasMatchingNotation objective) then return false
  return objective.getAppArgs == #[bound]

/-- One constrained variable uses set-builder notation; larger problems retain
an optimization layout. All bounds stay in order and at normal mathematical
size. Proof-dependent objectives retain proof names; mixed extrema stay nested. -/
private partial def variationalExtremum (op : Name) (e : Expr)
    (bounds : Array ExtremumBound := #[]) : LatexPrinterM LatexData := do
  if let some args := cargs? e op then
    let g ← ensureLam args.back! none
    let ty ← whnf (← inferType g)
    let proofBinder ← isProp ty.bindingDomain!
    return ← withBindingBodyUnusedName g fun name body => do
      let domain ← textOf ty.bindingDomain!
      let bound ← if proofBinder && !g.bindingBody!.hasLooseBVar 0 then pure domain
        else if proofBinder then pure tex!"{← renderBinderName name}:{domain}"
        else pure tex!"{← renderBinderName name}\\in {domain}"
      variationalExtremum op body (bounds.push {
        expr := ← getFVarFromUserName name, isProp := proofBinder, domain, tex := bound })
  guard (bounds.size ≥ 2 && bounds.any (·.isProp))
  let symbol := if op == ``iInf then "\\inf" else "\\sup"
  let (objective, tall) ← variationalObjective e
  -- A single constrained variable reads naturally as a set comprehension.
  -- Its ordinary TeX break opportunities are measured by each output adapter.
  -- Longer telescopes and tall objectives keep the optimization layout.
  if bounds.size == 2 && !bounds[0]!.isProp && bounds[1]!.isProp && !tall then
    if ← isExtremumVariable e bounds[0]!.expr then
      return .Atom (symbol ++ setComprehensionTex
        (objective ++ "\\in " ++ bounds[0]!.domain) bounds[1]!.tex) 1 none none
    return .Atom (symbol ++ setComprehensionTex objective
      (Tex.intercalate ",\\;\\allowbreak " (bounds.map (·.tex)))) 1 none none
  let rows := bounds.map fun bound =>
    (if bound.isProp then "\\text{subject to }" else "\\text{over }") ++ bound.tex
  return .Atom ("\\begin{aligned}[t]&" ++ symbol ++ "\\quad " ++ objective ++
    "\\\\&" ++ Tex.intercalate "\\\\&" rows ++ "\\end{aligned}") 2 none none

@[latex_pp_app any] def multilineVariationalObjective : LatexAppPrinter := fun f raw _ => do
  guard (f.isConstOf ``iInf || f.isConstOf ``iSup)
  variationalExtremum f.constName! (mkAppN f raw)


end MathPresentation

print_glyph "υ" := "\\ensuremath{\\upsilon}"


print_glyph "≤" := "\\ensuremath{\\leq}"
print_glyph "≥" := "\\ensuremath{\\geq}"
print_glyph "−" := "\\ensuremath{-}"
print_glyph "→" := "\\ensuremath{\\to}"
print_glyph "↦" := "\\ensuremath{\\mapsto}"
print_glyph "⨍" := "\\ensuremath{\\fint}"
print_glyph "△" := "\\ensuremath{\\triangle}"
print_glyph "∈" := "\\ensuremath{\\in}"
print_glyph "𝒯" := "\\ensuremath{\\mathcal T}"
print_glyph "‖" := "\\ensuremath{\\Vert}"
print_glyph "̊" := "\\ensuremath{{}^{\\circ}}"
print_glyph "□" := "\\ensuremath{\\square}"
print_glyph "∑" := "\\ensuremath{\\sum}"
print_glyph "ℓ" := "\\ensuremath{\\ell}"
print_glyph "⁺" := "\\ensuremath{{}^{+}}"
print_glyph "•" := "\\ensuremath{\\cdot}"
