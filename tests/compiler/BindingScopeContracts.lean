import LeanPrint.Compile
open Lean Meta Elab Command Term LeanPrint LeanPrint.Compiler
namespace BindingScopeContracts
private def field (j : Json) (k : String) := (j.getObjVal? k).toOption.getD Json.null
private def text (j : Json) (k : String) := (j.getObjValAs? String k).toOption.getD ""

/-- Deliberately invalid compact prose: it mentions no identity. Used data must
bypass this group instead of inheriting an introduction from its kernel type. -/
@[print_binder_group 2000] def fixtureGroups : BinderGroupPresentationCallback := fun bound => do
  unless bound.size == 1 && (← inferType bound[0]!.1).isConstOf ``Nat do return #[]
  let x := bound[0]!.1
  if (← x.fvarId!.getDecl).userName == `bad then
    return #[{start := 0, count := 1, tex := ← renderBinding x}]
  return #[{start := 0, count := 1, tex := "a natural number"}]

@[print_binder_introductions 2000] def fixtureIntroductions : BinderGroupIntroductionsCallback := fun bound _ => do
  if bound.size == 1 && (← bound[0]!.1.fvarId!.getDecl).userName == `bad then
    return #[{name := `outside_the_source_block}]
  return #[]

def groupedIdentity (n : Nat) : Nat := n
@[tex_notation "K(@n@)"]
def headOnlyImplicitData {n : Nat} : Nat := 0
theorem groupedReflexive (n : Nat) : n = n := rfl
@[tex_name "R" names := (n := "\\nu")]
theorem aliasedReflexive (n : Nat) : n = n := rfl
def badCertificate (bad : Nat) : Nat := bad

run_elab do
  for name in #[``groupedIdentity, ``headOnlyImplicitData, ``groupedReflexive, ``aliasedReflexive] do
    let result ← compileDeclaration {name, occurrenceId := name.toString}
    let named := result.declaration.context.find? (fun p => p.originalBinding.name == "n")
    -- Core-only theorem scope may remain in its logical tree rather than the
    -- promoted context. Check actual parameter identities wherever planned.
    if let some parameter := named then
      unless parameter.role == "parameter" do throwError "Data became anonymous: {name}"
    else if name == ``groupedIdentity || name == ``headOnlyImplicitData then
      throwError "Actual defining data introduction is missing: {name}"
    let raw := result.declaration.original.evidence.getD Json.null
    let definition := name == ``groupedIdentity || name == ``headOnlyImplicitData
    let root := if definition then field raw "definition" else field raw "type"
    if !definition && field root "binderGroup" != Json.null then
      let tree := Document.logicalTree root
      unless text tree "scopeKind" == "universal" do throwError "Anonymous data group survived"
      unless (field tree "bindings").getArr?.toOption.getD #[] |>.any (fun p => text p "name" == "n") do
        throwError "Used data has no actual introduction: {name}"
  let rejected : Bool ← try
    let result ← compileDeclaration {name := ``badCertificate, occurrenceId := "badCertificate"}
    pure <| decide (((field (field result.toJson "coverage") "counts").getObjValAs? Nat "fallback").toOption.getD 0 > 0)
  catch _ => pure true
  unless rejected do throwError "Out-of-block group certificate did not fail closed"

run_elab do
  let e ← elabTerm (← `(∀ (n : Nat), n = n)) none
  synthesizeSyntheticMVarsNoPostponing
  let (raw, _) ← withOptions (·.setBool `LeanTeX.navigation false) <|
    ((LeanPrint.expression (← instantiateMVars e)).run {}).run {}
  unless field raw "binderGroup" == Json.null do
    throwError "A navigation-off group was accepted without identity evidence"
-- Certificates are selection-time state: a later profile cannot supply names
-- retroactively, and an absent callback is authoritative after restoration.
run_elab do
  let env ← getEnv
  let empty ← binderGroupIntroductions.restore env #[]
  let before := captureProfileSnapshot empty
  let entries : Array HookEntry := #[{declaration := ``fixtureIntroductions, priority := 2000}]
  let later ← binderGroupIntroductions.restore empty entries
  let after := captureProfileSnapshot later
  let restoredBefore ← restoreProfileSnapshot later before
  unless (binderGroupIntroductions.snapshot restoredBefore).isEmpty do
    throwError "Late certificate callback leaked into an earlier selection"
  let restoredAfter ← restoreProfileSnapshot empty after
  let actual := (binderGroupIntroductions.snapshot restoredAfter).map (fun e => (e.declaration, e.priority))
  unless actual == entries.map (fun e => (e.declaration, e.priority)) do
    throwError "Captured certificate callback/priority was not restored"

end BindingScopeContracts
