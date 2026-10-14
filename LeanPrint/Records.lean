import LeanPrint.Registry
import LeanTeX.Builtins

/-! Literal fallback names for data-record types. Mathematical annotations take
precedence. Unlike paper notation, this fallback retains the qualified Lean name
and supplied parameters. An instance is implicit only when Lean can reconstruct
the same instance from the current context. -/

open Lean Meta LeanTeX LeanPrint

namespace LeanPrint

def recordTypeName? (name : Name) : CoreM (Option String) := do
  if (← lookup name).isSome || (← isExposed name) then return none
  unless (getStructureInfo? (← getEnv) name).isSome && !isClass (← getEnv) name do return none
  return some ("\\operatorname{" ++ name.toString.toLatex ++ "}")

/-- Canonical instance implementation terms are not mathematical parameters.
Explicit noncanonical instances remain visible, as do implicit data parameters. -/
def recordTypeArguments (args : Array Expr) (kinds : Array ParamKind) : MetaM (Array Expr) := do
  let mut visible := #[]
  for arg in args, kind in kinds do
    if ← isProof arg then continue
    let inferred ← if kind.bInfo.isInstImplicit then
        withoutModifyingState do
          try
            withOptions (fun o => maxHeartbeats.set o 10000) <| withCurrHeartbeats do
              isDefEq arg (← synthInstance (← inferType arg))
          catch _ => return false
      else pure false
    unless inferred do visible := visible.push arg
  return visible

end LeanPrint
