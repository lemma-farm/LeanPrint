import LeanPrint.Compile
import LeanPrint.Core.Decode
open Lean Meta Elab Command Term LeanPrint LeanPrint.Compiler
namespace DefinitionProofParameters
set_option linter.unusedVariables false
set_option linter.defProp false
class Witness (P : Prop) : Prop where
  out : P
set_option LeanPrint.compact true

def explicitProof (P : Prop) (h : P) : P := h
@[tex_name "\\alpha"]
def namedProof (P : Prop) (h : P) : P := h
@[tex_notation "S(@P@)"]
def templateProof (P : Prop) (h : P) : P := h

def headOnlyProof (P : Prop) {h : P} : Nat := 0
def implicitProof (P : Prop) {h : P} : P := h
def implicitData (P : Prop) {n : Nat} (h : P) : P := h
def hiddenProof (P : Prop) (h : P) (n : Nat) : Nat := n
def visibleInstance (P : Prop) [h : Witness P] : Witness P := h
def hiddenInstance (P : Prop) [h : Witness P] (n : Nat) : Nat := n
def shadowed (P : Prop) (h : P) : P → P := fun h => h

-- A domain-owned head presentation may explicitly retain a proof witness.
@[latex_pp_app any] def headOnlyProofPrinter : LeanTeX.LatexAppPrinter := fun f args _ => do
  guard (f.isConstOf ``headOnlyProof && args.size == 2)
  return atomTex ("J(" ++ (← textOf args[0]!) ++ ";" ++ (← textOf args[1]!) ++ ")")

private def field (j : Json) (k : String) := (j.getObjVal? k).toOption.getD Json.null
private def text (j : Json) (k : String) := (j.getObjValAs? String k).toOption.getD ""
private def array (j : Json) := j.getArr?.toOption.getD #[]
private def contains (s part : String) : Bool := decide ((s.splitOn part).length > 1)

run_elab do
  for (name, named) in #[( ``explicitProof, true), (``namedProof, true), (``templateProof, true), (``headOnlyProof, true), (``implicitProof, true),
      (``implicitData, true), (``hiddenProof, false),
      (``visibleInstance, true), (``hiddenInstance, false)] do
    let result ← compileDeclaration {name, occurrenceId := name.toString}
    let packet := result.toJson
    let decoded ← ofExcept <| Core.decodePlan packet
    unless decoded.toJson == packet do throwError "Definition plan failed strict decoding"
    let declaration := field (array (field packet "blocks"))[0]! "value"
    let parameters := array (field declaration "context")
    let some h := parameters.find? (fun p => text (field p "originalBinding") "name" == "h")
      | throwError "Proof parameter identity lost: {name}"
    unless text h "role" == (if named then "parameter" else "hypothesis") do
      throwError "Wrong visible/hidden proof role: {name}: {h}"
    if named then
      unless contains (text h "tex") "h" do throwError "Named proof has no introduction"
      let lhs := field (field (field (field declaration "displayBody") "expr") "equation") "lhs"
      unless !(text lhs "tex").isEmpty do throwError "Definition head absent"
      if name == ``namedProof && !contains (text lhs "tex") "\\alpha" then
        throwError "Authored symbolic name was discarded"
      if name == ``templateProof && !contains (text lhs "tex") "S(" then
        throwError "Authored notation template was discarded"
    else
      unless !(contains (text h "tex") "h") do
        throwError "Hidden proof/instance leaked its implementation name"
    -- A derived role must not replace the original mathematical type or source.
    let some source := result.declaration.original.source | throwError "Source missing"
    unless contains source.text name.getString! do throwError "Original source was replaced"
    let some evidence := result.declaration.original.evidence | throwError "Raw evidence missing"
    let rawParams := array (field (field evidence "definition") "parameters")
    let some raw := rawParams.find? (fun p => text p "name" == "h")
      | throwError "Original parameter evidence lost"
    unless (raw.getObjValAs? Bool "isProp").toOption == some true do
      throwError "Proof's propositional type category was falsified"

run_elab do
  let result ← compileDeclaration {name := ``shadowed, occurrenceId := "shadowing"}
  let named := result.declaration.context.filter (fun p => p.role == "parameter" && p.originalBinding.name != "P")
  unless named.size == 1 && named[0]!.originalBinding.name != "h" do
    throwError "Unused outer proof captured the inner proof's introduction"
@[tex_name "T"] class Token where
  value : Nat

def visibleDictionary (A : Token → Nat) [d : Token] : Nat := A d
def headOnlyDictionary [d : Token] (n : Nat) : Nat := n
theorem dictionaryEquality (A : Token → Nat) [d : Token] : A d = A d := rfl

run_elab do
  for (name, named) in #[( ``visibleDictionary, true), (``headOnlyDictionary, true)] do
    let result ← compileDeclaration {name, occurrenceId := name.toString}
    let packet := result.toJson
    let decoded ← ofExcept <| Core.decodePlan packet
    unless decoded.toJson == packet do throwError "Dictionary plan strict decode failed"
    let declaration := field (array (field packet "blocks"))[0]! "value"
    let some d := (array (field declaration "context")).find?
        (fun p => text (field p "originalBinding") "name" == "d")
      | throwError "Dictionary binding identity missing"
    unless text d "role" == (if named then "parameter" else "hypothesis") do
      throwError "Visible dictionary classification failed: {d}"
    if named && !contains (text d "tex") "d" then
      throwError "Visible dictionary unbound in defining equation"
    if name == ``headOnlyDictionary then
      let lhs := field (field (field (field declaration "displayBody") "expr") "equation") "lhs"
      let id := text (field d "originalBinding") "id"
      unless Document.referencesTypedDisplayedBinding lhs id do
        throwError "Defining head lost its exact dictionary reference"
    let some evidence := result.declaration.original.evidence | throwError "Evidence missing"
    let some raw := (array (field (field evidence "definition") "parameters")).find?
        (fun p => text p "name" == "d") | throwError "Raw dictionary evidence missing"
    unless (raw.getObjValAs? Bool "instance").toOption == some true &&
        (raw.getObjValAs? Bool "isProp").toOption == some false do
      throwError "Original dictionary category changed"
    unless (raw.getObjValAs? Bool "proofIndex").toOption == some false do
      throwError "Dictionary falsely classified as proof"

run_elab do
  let e ← elabTerm (← `(∀ (A : Token → Nat) [d : Token], A d = A d)) none
  synthesizeSyntheticMVarsNoPostponing
  let (raw, _) ← withOptions (·.setBool `LeanTeX.navigation true) <|
    ((LeanPrint.expression (← instantiateMVars e)).run {}).run {}
  let mut cursor := raw
  let mut found := false
  while text cursor "kind" == "forall" do
    if (cursor.getObjValAs? Bool "instance").toOption == some true then
      found := true
      let logical := LeanPrint.Document.logicalTree cursor
      unless text logical "scopeKind" == "universal" do
        throwError "Actual visible dictionary forall was anonymized"
      let some d := (array (field logical "bindings")).find? (fun p => text p "name" == "d")
        | throwError "Actual logical dictionary binding missing"
      unless (d.getObjValAs? Bool "displayIndex").toOption == some true do
        throwError "Derived dictionary binding lost named presentation role"
    cursor := field cursor "body"
  unless found do throwError "Actual dictionary forall fixture missing"

-- A reusable validator checks every rendered role, not only defining bodies.
run_cmd do
  let reference := Json.mkObj [("kind", toJson "reference"),
    ("target", Json.mkObj [("bindingId", toJson "outer")])]
  for role in #["head", "body", "hypothesis", "type", "qualifier"] do
    let view := Json.mkObj [("tex", toJson role), ("fragments", toJson #[reference])]
    if (Document.validateVisibleOuterBindings #["outer"] #[] #[(view, #[])]).isOk then
      throwError "Unbound reference accepted in {role}"
    unless (Document.validateVisibleOuterBindings #["outer"] #["outer"] #[(view, #[])]).isOk do
      throwError "Introduced reference rejected in {role}"
    unless (Document.validateVisibleOuterBindings #["outer"] #[] #[(view, #["outer"])]).isOk do
      throwError "An introduction was mistaken for a use in {role}"
  let inner := Json.mkObj [("fragments", toJson #[Json.mkObj [("kind", toJson "reference"),
    ("target", Json.mkObj [("bindingId", toJson "scoped-inner")])]])]
  unless (Document.validateVisibleOuterBindings #["outer"] #[] #[(inner, #[])]).isOk do
    throwError "A printer-local scoped identity was confused with an outer parameter"

end DefinitionProofParameters
