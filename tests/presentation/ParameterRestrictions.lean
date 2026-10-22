import LeanPrint.Presentation
import LeanPrint.Compiler
import LeanPrint.Core.Decode

/-! Declaration parameters may carry their own bounds without losing hypotheses
on several parameters, proof dependencies, or the original binder identities. -/
open Lean Meta Elab Command LeanPrint.Core

namespace ParameterRestrictions

@[tex_notation r"\theta_{@d@}(@p@,@q@,@s@,@t@)"]
def margin (d : ℕ) (p q s t : ℝ) : ℝ := d - p - q - s - t

def requested (d : ℕ) (_hd : 3 ≤ d) (p q s t : ℝ)
    (_hp : 1 < p) (_hq : 1 < q) (_hs : 0 < s) (_ht : 0 < t)
    (_hθ : 0 < margin d p q s t) : Prop := d = 3 ∧ p + q + s + t = 0

def coupled (x y : ℝ) (_h : x < y) : Prop := True
def derived (x : ℝ) (_h : 0 < x * x) : Prop := True
def selfMembership (x : ℕ) (_h : x ∈ ({x} : Set ℕ)) : Prop := True
def proofResult (d : ℕ) (h : 3 ≤ d) : h = h := rfl
def proofValue (d : ℕ) (h : 3 ≤ d) : ℕ :=
  let evidence := h
  @ite ℕ (3 ≤ d) (.isTrue evidence) d 0
def unpackAndBound (p : ℕ × ℕ) (d : ℕ) (_h : 3 ≤ d) : ℕ :=
  match p with
  | (a, b) => a + b + d
opaque proofType (d : ℕ) (h : 3 ≤ d) : Type
def laterType (d : ℕ) (h : 3 ≤ d) (x : proofType d h) := x
structure FieldUse (d : ℕ) (h : 3 ≤ d) where
  evidence : h = h

private def compile (name : Name) : TermElabM PlannedDeclaration := do
  let result ← LeanPrint.Compiler.compileDeclaration {name, occurrenceId := name.toString}
  return result.declaration

private def checkSeparate (name : Name) : TermElabM Unit := do
  let declaration ← compile name
  let hypotheses := declaration.context.filter (·.isProp)
  let #[hypothesis] := hypotheses
    | throwError "A coupled condition or referenced proof was absorbed: {name}"
  unless !hypothesis.id.isEmpty && hypothesis.originalBinding.kind == .hypothesis &&
      hypothesis.originalBinding.sources.isEmpty &&
      hypothesis.tex == hypothesis.originalBinding.type.tex do
    throwError "The separate proof lost its identity or visible condition: {name}"
  -- A dependent telescope may use one neutral Given row. Its heading is not
  -- evidence that the hypothesis was absorbed: every binding must remain in
  -- exactly the same order with its complete condition and source identity.
  let visible := declaration.contextRows.flatMap (·.bindings)
  unless toJson visible == toJson declaration.context do
    throwError "Context rows lost, changed, or reordered a protected binding: {name}"
  if name == ``laterType then
    unless declaration.contextRows.map (·.label) == #["Given"] do
      throwError "The dependent telescope should not repeat category headings"
    let some index := declaration.context.findIdx? (·.id == hypothesis.id)
      | throwError "Missing dependent proof identity"
    unless (declaration.context.extract (index + 1) declaration.context.size).any
        (fun binding => binding.originalBinding.type.references.contains hypothesis.id) do
      throwError "The later parameter lost its reference to the protected proof"

run_elab do
  let declaration ← compile ``requested
  unless declaration.contextRows.size == 2 do
    throwError "Expected one Parameters row and one Hypotheses row"
  let parameters := declaration.contextRows[0]!
  let hypotheses := declaration.contextRows[1]!
  unless parameters.label == "Parameters" && hypotheses.label == "Hypotheses" &&
      hypotheses.bindings.size == 1 && hypotheses.bindings[0]!.tex.contains "\\theta" do
    throwError "The coupled margin did not remain the sole hypothesis"
  let shown := String.intercalate ";" (parameters.bindings.toList.map (·.tex))
  unless shown.contains "\\mathbb{N}" && shown.contains "3" &&
      shown.contains "(1,\\infty)" && shown.contains "\\mathbb R_{>0}" do
    throwError "Missing parameter domain or bound: {shown}"
  let sources := parameters.bindings.flatMap (·.originalBinding.sources)
  unless sources.size == 10 do
    throwError "Grouped parameters lost an original variable or bound"
  let ids := sources.filterMap fun source => (source.getObjValAs? String "id").toOption
  unless ids.size == 10 && ids.toList.eraseDups.length == 10 do
    throwError "Grouped parameter identities were lost or duplicated"
  unless (sources.filter fun source =>
      (source.getObjValAs? Bool "isProp").toOption == some true).size == 5 do
    throwError "The five original comparison proofs were not retained"
  for name in [``coupled, ``derived, ``selfMembership, ``proofResult, ``proofValue,
      ``unpackAndBound, ``laterType, ``FieldUse] do
    checkSeparate name
  let unpacked ← compile ``unpackAndBound
  unless unpacked.context.any (fun binding =>
      binding.originalBinding.sources.size == 2) do
    throwError "The destructuring regression did not exercise its two component identities"

end ParameterRestrictions
