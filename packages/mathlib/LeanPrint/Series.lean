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

/-- A powered sum can use two rows without changing its grouping or exponent.
Both ordinary powers and extended-real powers use the same layout. -/
private def variationalObjective (e : Expr) : LatexPrinterM Tex := do
  let power := (cargs? e ``ENNReal.rpow).orElse (fun _ => cargs? e ``HPow.hPow)
  if let some args := power then
    if args.size ≥ 2 then
      let base := args[args.size - 2]!
      if let some sum := cargs? base ``HAdd.hAdd then
        let left ← textOf sum[sum.size - 2]!
        let right ← textOf sum.back!
        let exponent ← textOf args.back!
        return "\\left(\\begin{aligned}&" ++ left ++ "\\\\&{}+" ++ right ++
          "\\end{aligned}\\right)^{" ++ exponent ++ "}"
  limitOperand e

/-- Constrained extrema are displayed as an optimization problem. All binders
and constraints remain in their original order, at normal mathematical size.
A proof-dependent objective retains the proof's name. Mixed extrema stay nested. -/
private partial def variationalExtremum (op : Name) (e : Expr)
    (bounds : Array (Bool × Tex) := #[]) : LatexPrinterM LatexData := do
  if let some args := cargs? e op then
    let g ← ensureLam args.back! none
    let ty ← whnf (← inferType g)
    let proofBinder ← isProp ty.bindingDomain!
    return ← withBindingBodyUnusedName g fun name body => do
      let bound ← if proofBinder && !g.bindingBody!.hasLooseBVar 0 then textOf ty.bindingDomain!
        else if proofBinder then pure tex!"{← renderBinderName name}:{← textOf ty.bindingDomain!}"
        else pure tex!"{← renderBinderName name}\\in {← textOf ty.bindingDomain!}"
      variationalExtremum op body (bounds.push (proofBinder, bound))
  guard (bounds.size ≥ 2 && bounds.any (·.1))
  let symbol := if op == ``iInf then "\\inf" else "\\sup"
  let mut rows : Array Tex := #[]
  for (proof, bound) in bounds do
    rows := rows.push ((if proof then "\\text{subject to }" else "\\text{over }") ++ bound)
  let objective ← variationalObjective e
  return .Atom ("\\begin{aligned}[t]&" ++ symbol ++ "\\quad " ++ objective ++
    "\\\\[5pt]&" ++ Tex.intercalate "\\\\[2pt]&" rows ++ "\\end{aligned}") 2 none none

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
print_glyph "⨍" := "\\ensuremath{\\operatorname{avg}}"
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
