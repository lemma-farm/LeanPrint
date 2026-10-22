import LeanPrint.Presentation
import LeanPrint.Compiler

/-! Regularity restrictions retain the actual function, domain, and conditions. -/
open Lean Meta Elab Command

namespace RegularityBinders

def smooth (f : ℝ → ℂ) (_h : ContDiff ℝ (⊤ : ℕ∞) f) : Prop := True
def analytic (f : ℝ → ℝ) (_h : ContDiff ℝ ⊤ f) : Prop := True
def continuous (f : ℝ → ℂ) (_h : Continuous f) : Prop := True
def smoothOn (s : Set ℝ) (f : ℝ → ℂ) (_h : ContDiffOn ℝ (⊤ : ℕ∞) f s) : Prop := True
def continuousOn (s : Set ℝ) (f : ℝ → ℂ) (_h : ContinuousOn f s) : Prop := True
def partialApplication (f : ℝ → ℝ → ℝ) (_h : ContDiff ℝ (⊤ : ℕ∞) (f 0)) : Prop := True
def continuousApplication (f : ℝ → ℝ → ℝ) (_h : Continuous (f 0)) : Prop := True
def sliced (f : ℝ × ℝ → ℝ) (_h : ContDiff ℝ (⊤ : ℕ∞) (fun x => f (x, 0))) : Prop := True

@[tex "Smooth functions with two remaining conditions"]
def tests (U : Set ℝ) : Set (ℝ → ℝ) :=
  {f | ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ U}

private def check (name : Name) (functionIndex : Nat) (expected : Array String)
    (recognized : Bool := true) : TermElabM Unit := do
  forallTelescope (← getConstInfo name).type fun xs _ => do
    let condition ← inferType xs.back!
    let (presentation, _) ← ((MathPresentation.mathematicalRestrictionBinder condition).run {}).run {}
    if !recognized then
      unless presentation.isNone do throwError "Regularity of a slice was assigned to its function in {name}"
      return
    let some presentation := presentation | throwError "Missing regularity restriction in {name}"
    unless presentation.binder == xs[functionIndex]!.fvarId! do
      throwError "Regularity restriction changed its function identity in {name}"
    let some replacement := presentation.replacement | throwError "Missing complete binding in {name}"
    for required in expected do
      unless replacement.plain.contains required do
        throwError "Missing {required} in {name}: {replacement.plain}"
    if name == ``smooth || name == ``analytic then
      let args := condition.getAppArgs
      let (order, _) ← ((LeanTeX.latexPP args[args.size - 2]!).run {}).run {}
      unless replacement.plain.contains order.render.1.plain do
        throwError "Replacement omitted source-authored derivative-order evidence in {name}"

run_elab do
  check ``smooth 0 #["C^{", "infty", "_{\\mathbb R}", "(\\mathbb R;\\mathbb C)"]
  check ``analytic 0 #["omega", "(\\mathbb R;\\mathbb R)"]
  check ``continuous 0 #["C(\\mathbb R;\\mathbb C)"]
  check ``smoothOn 1 #["\\to", "\\text{ with }", "infty", "(s)"]
  check ``continuousOn 1 #["\\to", "\\text{ with }", "continuous on", "s"]
  check ``partialApplication 0 #[] false
  check ``continuousApplication 0 #[] false
  check ``sliced 0 #[] false
  let result ← LeanPrint.Compiler.compileDeclaration {name := ``tests, occurrenceId := "regularity-tests"}
  let .scope _ false bindings _ body _ _ := result.declaration.displayBody
    | throwError "The function comprehension lost its scope"
  unless bindings.size == 1 && bindings[0]!.tex.contains "C^{" &&
      bindings[0]!.tex.contains "(\\mathbb R;\\mathbb R)" do
    throwError "The comprehension did not introduce its smooth function: {bindings.map (·.tex)}"
  let .group _ _ remaining := body
    | throwError "Regularity compaction removed the remaining conjunction"
  unless remaining.size == 2 do
    throwError "Regularity compaction did not retain compact support and containment"

end RegularityBinders
