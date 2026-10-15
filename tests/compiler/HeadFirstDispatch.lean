import LeanPrint.Mathematics

/-! Generic application rules inspect the head before classifying arguments.
Their original registration order, scoped overrides, and template handling
must still determine the presentation. -/

open Lean Elab Term Meta LeanTeX LeanPrint MathPresentation

namespace HeadFirstDispatch

private def setNat : Expr := mkApp (mkConst ``Set [.zero]) (mkConst ``Nat)
private def setSetNat : Expr := mkApp (mkConst ``Set [.zero]) setNat

private def genericAppText (e : Expr) : MetaM String := do
  let kinds ← getParamKinds e
  let tex ← ((latexPPAppFor `any e.getAppFn e.getAppArgs kinds).run {}).run' {}
  return tex.render.1.plain

def scopedOverride : LatexAppPrinter := fun f raw _ => do
  guard (f.isConstOf ``Set && raw.size == 1 && raw[0]!.isConstOf ``Nat)
  return atom "SCOPED-SET"

section
attribute [local latex_pp_app any] scopedOverride

run_elab do
  let overridden ← genericAppText setNat
  let fallenThrough ← genericAppText setSetNat
  unless overridden == "SCOPED-SET" && fallenThrough.startsWith "\\mathcal P" do
    throwError "Scoped generic override or fallthrough changed: {overridden}, {fallenThrough}"

end

run_elab do
  let afterScope ← genericAppText setNat
  unless afterScope.contains "\\mathcal P" && !afterScope.contains "SCOPED-SET" do
    throwError "Scoped generic printer escaped its section: {afterScope}"

@[tex_notation "H(@x@,@y@)"] def templateTwo (x y : Nat) : Nat := x + y

run_elab do
  let partialExpr := mkApp (mkConst ``templateTwo) (mkNatLit 3)
  let complete := mkApp partialExpr (mkNatLit 4)
  let partialTex := (← runLatexPP partialExpr).render.1.plain
  let completeTex := (← runLatexPP complete).render.1.plain
  unless partialTex.contains "H(" && partialTex.contains "3" &&
      completeTex.contains "H(3,4)" do
    throwError "Registered template partial application changed: {partialTex}, {completeTex}"

end HeadFirstDispatch
