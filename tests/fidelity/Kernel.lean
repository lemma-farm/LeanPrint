import Lean

/-! Kernel equality checks adapted from the frozen AnalysisDefs fidelity checks.
The generated test supplies a separately elaborated `FidelitySnapshot` namespace.
This compares Lean types and definition bodies, never pretty-printed strings. -/
namespace LeanPrintFidelity
open Lean Meta

private def normalizeSnapshot (rename : NameMap Name) (actual snapshot : ConstantInfo)
    (value : Expr) : Expr :=
  let value := (value.instantiateLevelParams snapshot.levelParams
    (actual.levelParams.map Level.param)).replace fun expression =>
      match expression with
      | .const name levels => (rename.find? name).map (.const · levels)
      | _ => none
  value.replace fun expression =>
    match expression with
    | .proj name index receiver => (rename.find? name).map (.proj · index receiver)
    | _ => none

private def addKernelEquality (name : Name) (levels : List Name) (left right : Expr) : MetaM Unit := do
  let proof ← mkEqRefl left
  unless !proof.hasSorry do throwError "Fidelity proof contains a placeholder"
  addDecl (.thmDecl {name, levelParams := levels, type := ← mkEq left right, value := proof})

/-- A self-test rejects a deliberately false equality at the same kernel boundary. -/
def negativeControl : MetaM Unit := do
  let left := mkNatLit 0
  let right := mkNatLit 1
  let declaration : Declaration := .thmDecl {
    name := `LeanPrintFidelity.invalidControl
    levelParams := []
    type := ← mkEq left right
    value := ← mkEqRefl left }
  let options ← getOptions
  let result := (← getEnv).addDeclCore
    (Core.getMaxHeartbeats options).toUSize (maxRecDepth.get options).toUSize
    declaration none
  if result.isOk then throwError "Kernel accepted the deliberately false fidelity control"

/-- Record direct project dependencies on intentionally excluded historical APIs.
These are not certified equivalent merely because a renamed constant is present. -/
private def excludedDependencies (env : Environment) (start : Name)
    (excluded : Array Name) : Array Name × Array Name := Id.run do
  let mut queue := #[start]
  let mut seen : NameSet := {}
  let mut found : Array Name := #[]
  let mut generated : Array Name := #[]
  while !queue.isEmpty do
    let name := queue.back!
    queue := queue.pop
    if seen.contains name then continue
    seen := seen.insert name
    let user := privateToUserName name
    for exception in excluded do
      if exception.isPrefixOf user then
        if (user.toString.splitOn "._proof_").length > 1 then
          if !generated.contains exception then generated := generated.push exception
        else if !found.contains exception then found := found.push exception
    unless (`AnalysisDefsTargets).isPrefixOf user || (`Targets).isPrefixOf user do continue
    if let some info := env.find? name then
      queue := queue ++ info.type.getUsedConstants
      if let some value := info.value? then queue := queue ++ value.getUsedConstants
  return (found, generated)

def check (targets : Array Name) (excluded : Array Name := #[]) : MetaM Json := do
  negativeControl
  let env ← getEnv
  let constants := env.constants.toList
  let mut byUser : NameMap Name := {}
  for (name, _) in constants do byUser := byUser.insert (privateToUserName name) name
  let mut rename : NameMap Name := {}
  for (name, _) in constants do
    let user := privateToUserName name
    if (`FidelitySnapshot).isPrefixOf user then
      if let some actual := byUser.find? (user.replacePrefix `FidelitySnapshot .anonymous) then
        rename := rename.insert name actual
  let mut checks := targets
  let mut structureFields : Array Json := #[]
  for user in targets do
    let some name := byUser.find? user | throwError "Missing actual declaration {user}"
    if let some info := getStructureInfo? env name then
      let .inductInfo infoInductive ← getConstInfo name | throwError "Expected structure {user}"
      checks := checks ++ infoInductive.ctors.toArray
      for field in info.fieldInfo do checks := checks.push field.projFn
      structureFields := structureFields.push (Json.mkObj [
        ("name", toJson user.toString), ("fields", toJson (info.fieldInfo.map (·.projFn.toString)))])
  let mut result : Array Json := #[]
  let mut bodyCount := 0
  for user in checks do
    let user := privateToUserName user
    let some actualName := byUser.find? user | throwError "Missing actual declaration {user}"
    let some snapshotName := byUser.find? (`FidelitySnapshot ++ user)
      | throwError "Missing independent snapshot declaration {user}"
    let actual ← getConstInfo actualName
    let snapshot ← getConstInfo snapshotName
    unless actual.levelParams.length == snapshot.levelParams.length do
      throwError "Universe parameter count changed for {user}"
    let normalize := normalizeSnapshot rename actual snapshot
    addKernelEquality (`LeanPrintFidelity.types ++ user) actual.levelParams actual.type (normalize snapshot.type)
    let mut bodyChecked := false
    if let .defnInfo actualDef := actual then
      let .defnInfo snapshotDef := snapshot | throwError "Definition kind changed for {user}"
      addKernelEquality (`LeanPrintFidelity.bodies ++ user) actual.levelParams actualDef.value (normalize snapshotDef.value)
      bodyChecked := true
      bodyCount := bodyCount + 1
    let (excludedDirect, excludedGenerated) := excludedDependencies env actualName excluded
    result := result.push (Json.mkObj [
      ("declaration", toJson user.toString), ("typeKernelChecked", toJson true),
      ("bodyKernelChecked", toJson bodyChecked),
      ("dependsOnExcluded", toJson (excludedDirect.map Name.toString)),
      ("generatedHelpersFromExcluded", toJson (excludedGenerated.map Name.toString))])
  return Json.mkObj [
    ("status", toJson "pass"), ("negativeControlRejected", toJson true),
    ("selected", toJson (targets.map Name.toString)), ("typeEqualities", toJson checks.size),
    ("bodyEqualities", toJson bodyCount), ("structures", toJson structureFields),
    ("checks", toJson result)]

/-- The pinned CKN comparator supplies theorem signatures as separate axioms.
Only statement types are compared; its placeholder theorem proofs are not part
of this oracle. -/
def checkStatementTypes (pairs : Array (Name × Name)) : MetaM Json := do
  negativeControl
  let mut checks := #[]
  for (actualName, referenceName) in pairs do
    let actual ← getConstInfo actualName
    let reference ← getConstInfo referenceName
    unless actual.levelParams.length == reference.levelParams.length do
      throwError "Universe parameter count changed for {actualName}"
    let referenceType := reference.type.instantiateLevelParams reference.levelParams
      (actual.levelParams.map Level.param)
    addKernelEquality (`LeanPrintFidelity.statementTypes ++ actualName)
      actual.levelParams actual.type referenceType
    checks := checks.push (Json.mkObj [
      ("declaration", toJson actualName.toString),
      ("reference", toJson referenceName.toString),
      ("typeKernelChecked", toJson true)])
  return Json.mkObj [
    ("status", toJson "pass"), ("negativeControlRejected", toJson true),
    ("typeEqualities", toJson pairs.size), ("checks", toJson checks)]

end LeanPrintFidelity
