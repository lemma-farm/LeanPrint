import LeanTeX.Builtins
import LeanPrint.Registry

/-! Request-local disambiguation of binder names. This index stores collision
ordinals, not expressions or rendered output. Presentation remains the caller's
responsibility, including fresh semantic occurrence references. -/

open Lean LeanTeX
namespace LeanPrint

/-- Count preceding binders with exactly the same displayed spelling.

`policy` must identify one fixed naming algorithm. `spelling` must depend only
on its LocalDecl argument and the current Environment and Options, must not
change state, and must not inspect printer configuration, metavariables or local
instances. It is run once per declaration when the index is built.

Identity checks are deliberately conservative: separately allocated equal
snapshots rebuild the index. Retaining the keys prevents address reuse, and
Lean's immutable contexts make identical snapshots sufficient for reuse. Any
environment, context or option change replaces this single bounded cache. -/
def localNameOrdinal (policy : Name) (spelling : LocalDecl → CoreM String)
    (id : FVarId) : LatexPrinterM Nat := do
  let environment ← getEnv
  let localContext ← getLCtx
  let options ← getOptions
  if let some index := (← get).localNameIndex then
    if index.policy == policy &&
        (unsafe ptrEq index.environment environment) &&
        (unsafe ptrEq index.localContext localContext) &&
        (unsafe ptrEq index.options options) then
      return (index.ordinals.get? id).getD 0
  let ordinals ← profilePrinterM "LeanPrint.localNameIndex" options do
    let mut counts : Std.HashMap String Nat := {}
    let mut ordinals : FVarIdMap Nat := {}
    for declaration in localContext do
      let name ← spelling declaration
      let count := (counts[name]?).getD 0
      ordinals := ordinals.insert declaration.fvarId count
      counts := counts.insert name (count + 1)
    pure ordinals
  modify fun state => { state with
    localNameIndex := some { policy, environment, localContext, options, ordinals } }
  return (ordinals.get? id).getD 0

-- Profiles import this module before registering richer naming rules. Keep the
-- fallback here so importing the compiler later cannot override those rules.
/-- Core naming respects local presentation overrides and disambiguates equal
spellings while retaining the original free-variable identities and names. -/
private def coreLocalName (decl : LocalDecl) : CoreM Tex := do
  let key := `localName ++ decl.fvarId.name
  if let some presentation ← lookupLocalPresentation key then return presentation
  if let some view ← lookup key then return .text view.tex
  return .text decl.userName.simpMacroScopes.toLatex

latex_pp_rules (kind := fvar)
  | .fvar id => do
    let printed ← coreLocalName (← id.getDecl)
    let ordinal ← localNameOrdinal `LeanPrint.coreLocalName
      (fun decl => return (← coreLocalName decl).plain) id
    return atomTex <| if ordinal == 0 then printed else
      "(" ++ printed ++ ")_{" ++ toString ordinal ++ "}"

end LeanPrint
