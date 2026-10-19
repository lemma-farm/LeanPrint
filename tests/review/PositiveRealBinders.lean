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

run_elab do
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
