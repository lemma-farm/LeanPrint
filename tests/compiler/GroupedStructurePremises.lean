import LeanPrint.Bridge.LegacyDocument

open Lean Elab Command

namespace GroupedStructurePremises
private def obj := Json.mkObj
private def leaf (tex : String) : Json := obj [("kind", toJson "presentation"), ("tex", toJson tex)]
private def binder (name : String) (inst prop : Bool) (type body : Json) : Json :=
  obj [("kind", toJson "forall"), ("name", toJson name), ("id", toJson name),
    ("nameTex", toJson name), ("bindingTex", toJson (name ++ " : source type")),
    ("instance", toJson inst), ("isProp", toJson prop), ("type", type), ("body", body)]
private def grouped (e : Json) (count : Nat) (tex : String) : Json :=
  e.setObjVal! "binderGroup" (obj [("count", toJson count), ("tex", toJson tex)])
private def family := binder "i" false false (leaf "Nat") (leaf "Structures(Z(i))")
private def proofFamily := binder "i" false false (leaf "Nat") (leaf "P(i)")
private def conclusion := leaf "m(i) = m(i)"

private def checkSources (tree : Json) (expected : Array (String × Bool × Bool × Json)) : CommandElabM Unit := do
  let .ok bindings := tree.getObjValAs? (Array Json) "bindings" | throwError "Missing group binding"
  let .ok sources := bindings[0]!.getObjValAs? (Array Json) "sources" | throwError "Missing source witnesses"
  unless sources.size == expected.size do throwError "Lost original source count"
  for source in sources, (id, inst, prop, _type) in expected do
    unless (source.getObjValAs? String "id").toOption == some id &&
        (source.getObjValAs? Bool "instance").toOption == some inst &&
        (source.getObjValAs? Bool "isProp").toOption == some prop &&
        (source.getObjVal? "type").toOption == some
          (obj [("kind", toJson "forall"), ("name", toJson "i")]) do
      throwError "Original witness identity/role/type summary changed: {source}"

run_cmd do
  -- A nonpropositional structure family is a named choice of witnesses.
  let source := grouped (binder "m" true false family conclusion) 1 "m(i) is a chosen structure on Z(i)"
  let tree := LeanPrint.Document.logicalTree source
  if (tree.getObjVal? "premises").isOk then
    throwError "Structured type premises would override certified structure-witness prose"
  checkSources tree #[("m", true, false, family)]
  -- Decoration adds a separate logical view; every original source/type-tree
  -- field is retained byte-for-byte, including the entire dependent Pi body.
  let decorated := LeanPrint.Document.decorate (obj [("kind", toJson "theorem"), ("type", source)])
  let .ok retained := decorated.getObjVal? "type" | throwError "Missing original type"
  let .obj sourceFields := source | throwError "Malformed fixture"
  for (key, value) in sourceFields.toList do
    unless (retained.getObjVal? key).toOption == some value do
      throwError "Source/type tree changed at {key}"

  unless (tree.getObjVal? "body").toOption == some (LeanPrint.Document.logicalTree conclusion) do
    throwError "Group changed its conclusion"
  -- Multiple independently named instances retain each original source tree.
  let pair := grouped (binder "m" true false family (binder "n" true false family conclusion))
    2 "m(i), n(i) are chosen structures on Z(i)"
  let pairTree := LeanPrint.Document.logicalTree pair
  if (pairTree.getObjVal? "premises").isOk then throwError "Instance pair was logically expanded"
  checkSources pairTree #[("m", true, false, family), ("n", true, false, family)]
  -- Ordinary proof hypotheses must still expose their quantifiers and premises.
  for inst in [false, true] do
    let proof := grouped (binder "h" inst true proofFamily conclusion) 1 "authored proof summary"
    let proofTree := LeanPrint.Document.logicalTree proof
    unless (proofTree.getObjVal? "premises").isOk do throwError "Propositional premise expansion was suppressed"
    checkSources proofTree #[("h", inst, true, proofFamily)]
  -- A mixed group cannot hide a quantified proof behind its structure prose.
  let mixed := grouped (binder "m" true false family (binder "h" false true proofFamily conclusion))
    2 "mixed summary"
  let mixedTree := LeanPrint.Document.logicalTree mixed
  unless (mixedTree.getObjVal? "premises").isOk do throwError "Mixed group's proof expansion disappeared"
  checkSources mixedTree #[("m", true, false, family), ("h", false, true, proofFamily)]
  -- Without an explicit certified group the old structure remains untouched.
  let ungrouped := LeanPrint.Document.logicalTree (binder "m" true false family conclusion)
  unless (ungrouped.getObjVal? "premises").isOk do throwError "Ungrouped source changed"
  logInfo "Grouped structure choices retain full source types alongside witness names; proof and mixed premises still expand."
end GroupedStructurePremises
