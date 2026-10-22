import LeanPrint.Presentation
import LeanPrint.Compiler

/-! Positive-real witnesses preserve their actual domain and source condition. -/
open Lean Meta Elab Command

namespace PositiveRealBinders

def positive (x : ℝ) (_h : 0 < x) : Prop := True
def reversed (x : ℝ) (_h : x > 0) : Prop := True
def shifted (x : ℝ) (_h : 0 < x + 1) : Prop := True
def nonzeroBound (x : ℝ) (_h : 1 < x) : Prop := True
def annotatedZero (x : ℝ) (_h : (0 : ℝ) < x) : Prop := True
def customOrder (x : ℝ) (order : LT ℝ) (_h : @LT.lt ℝ order 0 x) : Prop := True

theorem positiveWitness : ∃ lower upper : ℝ, 0 < lower ∧ lower = upper := by
  exact ⟨1, 1, zero_lt_one, rfl⟩

theorem epsilonDelta : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ = ε := by
  intro ε hε
  exact ⟨ε, hε, rfl⟩

private def checkQuantifierDomains : TermElabM Unit := do
  let result ← LeanPrint.Compiler.compileDeclaration {name := ``epsilonDelta, occurrenceId := "epsilon-delta"}
  let .scope _ false universal _ (.scope _ false existential _ conclusion _ _) _ _ := result.declaration.body
    | throwError "The universal/existential quantifier order changed"
  unless universal.size == 1 && existential.size == 1 do
    throwError "The epsilon/delta binder count changed"
  for binding in universal ++ existential do
    unless binding.tex.contains "\\mathbb R_{>0}" do
      throwError "Quantifiers disagree on the positive-real domain: {universal.map (·.tex)} / {existential.map (·.tex)}"
    unless !binding.originalBinding.sources.isEmpty do
      throwError "A positive-real binder lost its source evidence"
  let .formula equation := conclusion | throwError "The delta/epsilon equation disappeared"
  unless equation.tex.contains "=" do throwError "The quantified conclusion changed"
  let epsilonIds := universal[0]!.originalBinding.sources.filterMap fun source =>
    if (source.getObjValAs? Bool "isProp").toOption == some false then
      (source.getObjValAs? String "id").toOption else none
  let deltaId := existential[0]!.id
  unless epsilonIds.size == 1 && !epsilonIds[0]!.isEmpty && !deltaId.isEmpty &&
      epsilonIds[0]! != deltaId && equation.references.contains epsilonIds[0]! &&
      equation.references.contains deltaId do
    throwError "The quantified conclusion lost a binder identity"
  unless universal[0]!.originalBinding.sources.any (fun source =>
      (source.getObjVal? "type" >>= (·.getObjValAs? String "tex")).toOption.any (·.contains "0 <")) &&
      existential[0]!.originalBinding.sources.any (fun source =>
        (source.getObjValAs? String "tex").toOption.any (·.contains "0 <")) do
    throwError "A quantifier lost its original positivity condition"

private def check (name : Name) (recognized : Bool) (domain : String := "\\mathbb R_{>0}") : TermElabM Unit := do
  forallTelescope (← getConstInfo name).type fun xs _ => do
    let condition ← inferType xs.back!
    let (presentation, _) ← ((MathPresentation.mathematicalRestrictionBinder condition).run {}).run {}
    unless (presentation.bind (·.replacement)).isSome == recognized do
      throwError "Unexpected positive-real abbreviation in {name}"
    if let some presentation := presentation then
      unless presentation.binder == xs[0]!.fvarId! do
        throwError "Positive-real abbreviation changed its variable in {name}"
      let shown := (presentation.replacement.map (·.plain)).getD ""
      unless shown.contains domain do
        throwError "Positive-real abbreviation omitted its real domain in {name}"
      let (groups, _) ← ((MathPresentation.boundedGroups (xs.map (·, false))).run {}).run {}
      unless groups.map (·.tex.plain) == #[shown] do
        throwError "Grouped and individual binders disagree in {name}: {groups.map (·.tex.plain)} / {shown}"

run_elab do
  checkQuantifierDomains
  check ``positive true
  check ``reversed true
  check ``nonzeroBound true "(1,\\infty)"
  for name in [``shifted, ``annotatedZero, ``customOrder] do check name false
  let result ← LeanPrint.Compiler.compileDeclaration {name := ``positiveWitness, occurrenceId := "positive-real"}
  let .scope _ false bindings _ _ _ _ := result.declaration.body
    | throwError "Positive witnesses lost their existential scope"
  unless bindings.size == 2 && bindings[0]!.tex.contains "\\mathbb R_{>0}" &&
      bindings[1]!.tex.contains "\\mathbb R" do
    throwError "Positive witness lost its domain or the second real witness"
  unless !bindings[0]!.originalBinding.sources.isEmpty do
    throwError "Positive-real abbreviation omitted the original comparison evidence"

section
attribute [local tex_name "K"] Real
run_elab check ``positive true "K_{>0}"
end

run_elab check ``positive true

end PositiveRealBinders
