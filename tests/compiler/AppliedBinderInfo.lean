import LeanTeX.Builtins

set_option warn.classDefReducibility false

/-! The fast applied-argument classification must preserve the telescope's
actual binder annotations. A class-typed ordinary implicit binder is not an
instance binder, and applications can continue through a function-valued
result or an irreducible alias. -/

open Lean Elab Term Meta LeanTeX

namespace AppliedBinderInfo

class Paint where
  shade : Nat

instance defaultPaint : Paint := ⟨1⟩
def alternativePaint : Paint := ⟨2⟩

def tail [Paint] : Nat := Paint.shade
def ordinaryImplicit {paint : Paint} : Nat := paint.shade
def instanceImplicit [paint : Paint] : Nat := paint.shade

@[irreducible] def AliasInst : Type := ∀ [Paint], Nat
def aliased : AliasInst := by
  unfold AliasInst
  exact fun [paint : Paint] => paint.shade

private def checkAppliedBinders (e : Expr) (expected : Array Bool)
    (expectComplete : Bool) : MetaM Unit := do
  let args := e.getAppArgs
  let cached ← Meta.withTransparency .all <| Meta.getFunInfoNArgs e.getAppFn args.size
  let legacy ← getParamKinds e
  let actual := cached.paramInfo.map (·.binderInfo.isInstImplicit)
  let previous := (legacy.extract 0 args.size).map (·.bInfo.isInstImplicit)
  unless (cached.paramInfo.size == args.size) == expectComplete &&
      (if expectComplete then actual == expected else true) && previous == expected do
    throwError "Applied binder classification changed: cached={actual}, previous={previous}, expected={expected}"

run_elab do
  let ordinary ← elabTerm (← `(term| @ordinaryImplicit alternativePaint)) none
  let direct ← elabTerm (← `(term| @instanceImplicit alternativePaint)) none
  synthesizeSyntheticMVarsNoPostponing
  let tailType := (← getConstInfo ``tail).type
  let idTail := mkAppN (mkConst ``id [.zero])
    #[tailType, mkConst ``tail, mkConst ``alternativePaint]
  checkAppliedBinders idTail #[false, false, true] false
  checkAppliedBinders (← instantiateMVars ordinary) #[false] true
  checkAppliedBinders (← instantiateMVars direct) #[true] true
  -- Build the application explicitly: elaboration of an irreducible function
  -- type need not accept ordinary application syntax at default transparency.
  checkAppliedBinders (mkApp (mkConst ``aliased) (mkConst ``alternativePaint)) #[true] false

run_elab do
  let canonical ← elabTerm (← `(term| @instanceImplicit defaultPaint)) none
  synthesizeSyntheticMVarsNoPostponing
  let canonical ← instantiateMVars canonical
  let canonicalTex := (← runLatexPP canonical).render.1.plain
  withLocalDeclD `alternative (mkConst ``Paint) fun alternative => do
    let alternativeExpr := mkApp (mkConst ``instanceImplicit) alternative
    let alternativeTex := (← runLatexPP alternativeExpr).render.1.plain
    unless (canonicalTex.splitOn "\\LeanCode").length == 1 &&
        (alternativeTex.splitOn "\\LeanCode").length > 1 do
      throwError "Local alternative instance lost its qualifier: canonical={canonicalTex}, alternative={alternativeTex}"

end AppliedBinderInfo
