import LeanPrint.Compile
import LeanPrint.Core.Decode
import LeanPrint.Mathematics

open Lean Meta Elab Term LeanPrint

namespace PropositionStructureExpansion

@[tex_expand] structure Empty : Prop

@[tex_expand] structure Single (p : Prop) : Prop where
  condition : p

@[tex_expand, tex_notation "HIDDEN(@p@,@x@)"]
structure Conditions {α : Type u} (p : α → Prop) (x : α) : Prop where
  here : p x
  everywhere : ∀ y, p y
  self : x = x

-- Proof parameters remain in scope; only dependencies on fields are rejected.
@[tex_expand] structure ProofParameter (p : Prop) (h : p) : Prop where
  same : h = h

structure Data where
  value : Nat

structure Child (p : Nat → Prop) extends Data where
  /-- The underlying data satisfy all the preceding conditions. -/
  suitable : Conditions p toData.value

structure Dependent (p : Prop) : Prop where
  first : p
  second : first = first

/-- error: tex_expand requires independent structure fields -/
#guard_msgs in
attribute [tex_expand] Dependent

/-- error: tex_expand requires a proposition structure -/
#guard_msgs in
attribute [tex_expand] Data

inductive Choice : Prop where
  | left | right

/-- error: tex_expand requires a definition or proposition structure -/
#guard_msgs in
attribute [tex_expand] Choice

private def elaborated (stx : Syntax) : TermElabM Expr := do
  let e ← elabTerm stx none
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

private def checkExpansion (source expected : Syntax) : TermElabM Unit := do
  let some actual ← presentationExpansion? (← elaborated source)
    | throwError "Expected explicit proposition expansion"
  unless ← isDefEq actual (← elaborated expected) do
    throwError "Wrong constructor conditions: {actual}"
  if actual.hasMVar || actual.hasLooseBVars then
    throwError "Expansion introduced unbound witnesses"

run_elab do
  checkExpansion (← `(Empty)) (← `(True))
  checkExpansion (← `(Single False)) (← `(False))
  checkExpansion (← `(Conditions (fun n : Nat => n = 0) 1))
    (← `((1 = 0) ∧ (∀ n : Nat, n = 0) ∧ (1 = 1)))
  checkExpansion (← `(ProofParameter True True.intro))
    (← `(True.intro = True.intro))
  -- Abstract universe-polymorphic parameters must survive constructor instantiation.
  forallTelescope (← getConstInfo ``Conditions).type fun params _ => do
    let original := mkAppN (mkConst ``Conditions [Level.param `u]) params
    let some expanded ← presentationExpansion? original | throwError "Abstract expansion missing"
    unless (Lean.collectFVars {} expanded).fvarIds.contains params[1]!.fvarId! &&
        (Lean.collectFVars {} expanded).fvarIds.contains params[2]!.fvarId! do
      throwError "Expansion lost abstract parameter identities"
  if (← presentationExpansion? (← elaborated (← `(Conditions (fun n : Nat => n = 0))))).isSome then
    throwError "Partial application was expanded"
  let e ← elaborated (← `(Conditions (fun n : Nat => n = 0) 1))
  if (← withOptions (suppressExpansion.set · ``Conditions) <| presentationExpansion? e).isSome then
    throwError "Expansion ignored signature suppression"
  let tex := (← LeanTeX.runLatexPP e).render.1.plain
  unless tex.contains "\\wedge" && !tex.contains "HIDDEN" do
    throwError "Shorthand notation hid explicit field expansion: {tex}"
  let suppressed ← withOptions (suppressExpansion.set · ``Conditions) <| LeanTeX.runLatexPP e
  unless suppressed.render.1.plain.contains "HIDDEN" do
    throwError "Suppressed signatures lost their annotated name"
  let (json, _) ← ((expression e).run {}).run {}
  unless (json.getObjValAs? String "expandedFrom").toOption == some (``Conditions).toString &&
      json.compress.contains "sequence" do
    throwError "Structural expansion lost origin or conjunction layout"

structure Scoped (p : Prop) : Prop where
  condition : p

section
attribute [local tex_expand] Scoped
run_elab do
  checkExpansion (← `(Scoped False)) (← `(False))
end

run_elab do
  if (← presentationExpansion? (← elaborated (← `(Scoped False)))).isSome then
    throwError "Local expansion leaked outside its scope"

namespace LocalProfile
attribute [scoped tex_expand] Scoped
end LocalProfile

section
open scoped LocalProfile
run_elab do
  checkExpansion (← `(Scoped False)) (← `(False))
end

run_elab do
  if (← presentationExpansion? (← elaborated (← `(Scoped False)))).isSome then
    throwError "Scoped expansion leaked outside its scope"

run_elab do
  let result ← Compiler.compileDeclaration {name := ``Child, occurrenceId := "child"}
  let original := result.declaration.original
  unless original.fields.size == 2 && original.fields[1]!.id == "suitable" do
    throwError "Expansion replaced the original suitable field"
  unless original.source.any (·.text.contains "suitable : Conditions p toData.value") do
    throwError "Expansion lost literal Lean source"
  unless original.parents.size == 1 && original.parents[0]!.fields.size == 1 &&
      result.declaration.parents[0]!.fields.isEmpty do
    throwError "Predicate expansion changed inherited field evidence or display"
  let some evidence := original.evidence | throwError "Missing source expression evidence"
  unless evidence.compress.contains "expandedFrom" && evidence.compress.contains "Conditions" do
    throwError "Expanded conditions lost their predicate origin"
  let field := original.fields[1]!
  unless field.name == "suitable" && field.binderId.isSome do
    throwError "The source field lost its name or binder identity"
  for descriptions in #[Core.FieldDescriptionPolicy.sourceOnly, .display, .preferDescription] do
    let planned := Core.planDeclaration original {fieldDescriptions := descriptions}
    unless planned.fields.size == 1 && planned.fields[0]!.original.name == "suitable" do
      throwError "Description policy changed the original field"
    let .group .sequence _ _ := planned.fields[0]!.body
      | throwError "A field description replaced its expanded mathematical conditions"
  unless (← ofExcept <| Core.decodePlan result.toJson).toJson == result.toJson &&
      result.compilation.planned.coverage.accountingComplete do
    throwError "Expanded predicate failed canonical plan validation"
  let (own, _) ← ((declaration ``Conditions).run {}).run {}
  unless (own.getObjValAs? String "lhs").toOption.any (·.contains "HIDDEN") do
    throwError "The predicate's own signature expanded into its body"

end PropositionStructureExpansion
