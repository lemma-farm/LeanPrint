import Lean

/-! Strict comparison of valid LeanPrint experiment packets modulo generated
local identity allocation. This is not a schema validator or a mathematical
equivalence checker. Every position, value and presentation string must agree;
only explicitly identified local-identity slots permit a consistent bijection. -/

open Lean
namespace LeanPrint.Performance

private def generatedIdentity? (value : String) : Option (Bool × Nat) := do
  let (encoded, marker) ←
    if value.startsWith "_uniq." then some (false, "_uniq.")
    else if value.startsWith "2_1_0_5_95_117_110_105_113_" then
      some (true, "2_1_0_5_95_117_110_105_113_")
    else none
  let number ← (value.drop marker.length).toString.toNat?
  guard (value == marker ++ toString number)
  return (encoded, number)

private structure IdentityMap where
  forward : Std.HashMap Nat Nat := {}
  backward : Std.HashMap Nat Nat := {}

private def has (record : Json) (field : String) : Bool :=
  (record.getObjVal? field).isOk

/-- A bare `id` also occurs on declarations and arbitrary source metadata, so
it is an identity slot only in known binder/evidence/navigation record shapes. -/
private def localIdRecord (record : Json) : Bool :=
  let kind := (record.getObjValAs? String "kind").toOption.getD ""
  ["var", "forall", "lambda", "let", "scope", "variable", "hypothesis", "instance"].contains kind ||
    (has record "bindingId" && has record "occurrence") ||
    (has record "bindingTex" && has record "name" && has record "type") ||
    (has record "originalBinding" && has record "role")

private def identityField (record : Json) (parent key : String) : Bool :=
  if key == "id" then
    localIdRecord record ||
      (parent == "sources" && has record "name" &&
        (record.getObj?.toOption.map (·.toList.length) |>.getD 0) ≤ 3)
  else ["bindingId", "binderId", "restrictsBinder", "references", "sourceIds"].contains key

private def literalField (key : String) : Bool :=
  ["source", "sourceSpan", "sourceOwner", "provenance"].contains key

private partial def compare (left right : Json) (path : String)
    (identities : IdentityMap) (inIdentityField : Bool := false)
    (parent : String := "") (literal : Bool := false) : Except String IdentityMap := do
  match left, right with
  | .str a, .str b =>
    if inIdentityField && !literal then
      match generatedIdentity? a, generatedIdentity? b with
      | some (formA, idA), some (formB, idB) =>
        unless formA == formB do throw s!"{path}: identity representation changed"
        if let some seen := identities.forward[idA]? then
          unless seen == idB do throw s!"{path}: inconsistent generated identity"
        if let some seen := identities.backward[idB]? then
          unless seen == idA do throw s!"{path}: generated identities merged"
        return { forward := identities.forward.insert idA idB, backward := identities.backward.insert idB idA }
      | some _, none | none, some _ =>
        throw s!"{path}: generated identity became literal or vice versa"
      | none, none => pure ()
    unless a == b do throw s!"{path}: string differs"
    return identities
  | .arr as_, .arr bs =>
    unless as_.size == bs.size do throw s!"{path}: array size differs"
    let mut found := identities
    for i in [:as_.size] do
      found ← compare as_[i]! bs[i]! s!"{path}[{i}]" found inIdentityField parent literal
    return found
  | .obj as_, .obj bs =>
    unless as_.toList.length == bs.toList.length do throw s!"{path}: object size differs"
    let mut found := identities
    for (key, value) in as_.toList do
      let some other := bs.get? key | throw s!"{path}.{key}: missing field"
      let isIdentity := identityField left parent key && identityField right parent key
      found ← compare value other s!"{path}.{key}" found isIdentity key
        (literal || literalField key)
    return found
  | _, _ =>
    unless left == right do throw s!"{path}: non-string value differs"
    return identities

/-- Compare packets exactly except for one global bijection on generated
local identities in typed slots. Plain and encoded references share that same
bijection. Array order, scopes, occurrence numbers, source and TeX stay exact. -/
def comparePackets (left right : Json) : Except String Unit := do
  let _ ← compare left right "$" {}
  return ()

end LeanPrint.Performance
