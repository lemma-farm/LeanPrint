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

def implicitProof (P : Prop) {h : P} : P := h
def implicitData (P : Prop) {n : Nat} (h : P) : P := h
def hiddenProof (P : Prop) (h : P) (n : Nat) : Nat := n
def visibleInstance (P : Prop) [h : Witness P] : Witness P := h
def hiddenInstance (P : Prop) [h : Witness P] (n : Nat) : Nat := n
def shadowed (P : Prop) (h : P) : P → P := fun h => h

private def field (j : Json) (k : String) := (j.getObjVal? k).toOption.getD Json.null
private def text (j : Json) (k : String) := (j.getObjValAs? String k).toOption.getD ""
private def array (j : Json) := j.getArr?.toOption.getD #[]
private def contains (s part : String) : Bool := decide ((s.splitOn part).length > 1)

run_elab do
  for (name, named) in #[( ``explicitProof, true), (``namedProof, true), (``templateProof, true), (``implicitProof, true),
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
end DefinitionProofParameters
