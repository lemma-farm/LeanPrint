import LeanPrint.Bridge.Legacy

/-! Negative schema-2 ingress checks against a real CKN target export.
The test reads an existing artifact and writes no `.olean` or plan output. -/

open Lean

private def removeKey (value : Json) (key : String) : Json :=
  match value with
  | .obj fields => Json.mkObj (fields.toList.filter (fun entry => entry.1 != key))
  | other => other

private def requireArray (value : Json) (key : String) : IO (Array Json) :=
  match value.getObjValAs? (Array Json) key with
  | .ok entries => pure entries
  | .error error => throw <| IO.userError s!"Missing source-derived `{key}` array: {error}"

private def replaceFirst (value : Json) (collection key : String) : IO Json := do
  let entries ← requireArray value collection
  let some first := entries[0]? | throw <| IO.userError s!"Empty `{collection}` fixture"
  return value.setObjVal! collection <| Json.arr (entries.set! 0 (removeKey first key))

private def singleton (root declaration : Json) : Json :=
  root.setObjVal! "declarations" (Json.arr #[declaration])

private def expectValid (label : String) (value : Json) : IO Unit :=
  match LeanPrint.Bridge.Legacy.document value with
  | .ok _ => pure ()
  | .error error => throw <| IO.userError s!"{label} baseline was rejected: {error}"

private def expectMissing (label : String) (value : Json) (key : String) : IO Unit :=
  match LeanPrint.Bridge.Legacy.document value with
  | .ok _ => throw <| IO.userError s!"{label}: omitted `{key}` was accepted"
  | .error error =>
    unless (error.splitOn s!"missing `{key}`").length == 2 do
      throw <| IO.userError s!"{label}: unexpected rejection: {error}"

def main : IO UInt32 := do
  let source ← IO.FS.readFile "output/targets/ckn-targets/legacy.json"
  let root ← match Json.parse source with
    | .ok value => pure value
    | .error error => throw <| IO.userError s!"Invalid real CKN export: {error}"
  let declarations ← requireArray root "declarations"
  let some recordDecl := declarations[0]? | throw <| IO.userError "No CKN structure"
  let some definition := declarations[3]? | throw <| IO.userError "No CKN definition"
  unless (recordDecl.getObjValAs? String "name").toOption ==
      some "Targets.CKN.HasEnergyRegularityOn" do
    throw <| IO.userError "Structure fixture identity changed"
  unless (definition.getObjValAs? String "kind").toOption == some "definition" do
    throw <| IO.userError "Definition fixture kind changed"
  expectValid "structure" (singleton root recordDecl)
  expectValid "definition" (singleton root definition)
  for key in #["isProp", "instance"] do
    let changed ← replaceFirst recordDecl "parameters" key
    expectMissing s!"structure parameter {key}" (singleton root changed) key
  for key in #["isProp", "parent"] do
    let changed ← replaceFirst recordDecl "fields" key
    expectMissing s!"structure field {key}" (singleton root changed) key
  let detail ← match definition.getObjVal? "definition" with
    | .ok value => pure value
    | .error error => throw <| IO.userError s!"Missing definition details: {error}"
  let changedParameters ← replaceFirst detail "parameters" "instance"
  expectMissing "definition parameter instance"
    (singleton root (definition.setObjVal! "definition" changedParameters)) "instance"
  expectMissing "definition isProp"
    (singleton root (definition.setObjVal! "definition" (removeKey detail "isProp"))) "isProp"
  IO.println "Schema-2 ingress accepted source-derived baselines and rejected six omitted semantic flags"
  return 0
