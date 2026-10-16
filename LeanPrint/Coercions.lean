import Lean.Meta

/-! Recognition of coercions that expose a direct parent structure. This module
knows Lean's coercion classes and structure metadata, but no mathematical profile
or output format. A coercion is not assumed to be an inclusion or injective. -/
namespace LeanPrint
open Lean Meta

structure ProjectionCoercionIdentity where
  family : Name
  owner : Name
  parent : Name
  projection : Name

/-- These expressions live in the telescope supplied to `withProjectionCoercion?`.
Do not retain them outside its continuation. -/
structure ProjectionCoercionView extends ProjectionCoercionIdentity where
  parameters : Array Expr
  sourceType : Expr
  targetType : Expr
  map : Expr

/-- Recognize only registered `Coe`/`CoeOut` instances definitionally equal to a
direct subobject projection. Ordinary fields, computed maps, function/sort
coercions, and composed parent paths are deliberately outside this first API.
Recognition neither synthesizes instances nor changes the caller's metavariables. -/
def withProjectionCoercion? {m : Type → Type} [Monad m] [MonadControlT MetaM m]
    [MonadLiftT MetaM m] (name : Name)
    (k : ProjectionCoercionView → m α) : m (Option α) := do
  let env ← (getEnv : MetaM Environment)
  unless isInstanceCore env name do return none
  let .defnInfo ci ← (getConstInfo name : MetaM ConstantInfo) | return none
  if ci.value.hasSorry then return none
  forallTelescope ci.type fun parameters type => do
    let type ← whnfR type
    let some family := type.getAppFn.constName? | return none
    unless (family == ``Coe || family == ``CoeOut) && type.getAppNumArgs == 2 do
      return none
    let sourceType := type.getAppArgs[0]!
    let targetType := type.getAppArgs[1]!
    let some owner := (← whnfR sourceType).getAppFn.constName? | return none
    let some parent := (← whnfR targetType).getAppFn.constName? | return none
    let some info := getStructureInfo? env owner | return none
    unless isStructure env parent do return none
    if (← isProp sourceType) || (← isProp targetType) then return none
    let instanceValue := mkAppN (mkConst name (ci.levelParams.map Level.param)) parameters
    let coe ← mkProjection instanceValue `coe
    let found ← withLocalDeclD `self sourceType fun receiver => do
      let mut candidates : Array (Name × Expr) := #[]
      for field in info.fieldNames do
        unless (isSubobjectField? env owner field).isSome do continue
        let projected ← mkProjection receiver field
        let same ← (show MetaM Bool from withoutModifyingState do
          return (← isDefEq (← inferType projected) targetType) &&
            (← isDefEq (mkApp coe receiver) projected))
        if same then
          let projection := projected.getAppFn.constName!
          candidates := candidates.push (projection, mkAppN projected.getAppFn projected.getAppArgs.pop)
      return if candidates.size == 1 then candidates[0]? else none
    let some (projection, map) := found | return none
    return some (← k {parameters, family, owner, parent, projection, sourceType, targetType, map})

end LeanPrint
