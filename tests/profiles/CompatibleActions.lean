import LeanPrint.Presentation
import Mathlib.Analysis.Complex.RealDeriv

open Lean Elab Command Term LeanTeX
open ComplexConjugate

set_option linter.unusedVariables false
set_option warn.classDefReducibility false
set_option linter.unusedSimpArgs false

/- These tests specify the mathematical distinction independently of the
renderer: both actions use the very same additive group and complex norm. -/
namespace CompatibleActionsTest
noncomputable def conjugateSpace : NormedSpace ℂ ℂ where
  smul a z := conj a * z
  one_smul z := by change conj 1 * z = z; simp
  mul_smul a b z := by change conj (a*b) * z = conj a * (conj b * z); simp [mul_assoc]
  smul_zero a := by change conj a * 0 = 0; simp
  smul_add a z w := by change conj a * (z+w) = conj a*z+conj a*w; simp [mul_add]
  add_smul a b z := by change conj (a+b)*z = conj a*z+conj b*z; simp [add_mul]
  zero_smul z := by change conj 0*z=0; simp
  norm_smul_le a z := by change ‖conj a * z‖ ≤ ‖a‖*‖z‖; simp [norm_mul]

noncomputable def standardSpace : NormedSpace ℂ ℂ := inferInstance

example : @SMul.smul ℂ ℂ standardSpace.toModule.toSMul Complex.I 1 = Complex.I := by
  change Complex.I * 1 = Complex.I
  simp
example : @SMul.smul ℂ ℂ conjugateSpace.toModule.toSMul Complex.I 1 = -Complex.I := by
  change conj Complex.I * 1 = -Complex.I
  simp

private def present (stx : Syntax) : CommandElabM LatexData := liftTermElabM do
  let e ← elabTerm stx none
  synthesizeSyntheticMVarsNoPostponing
  runLatexPP (← instantiateMVars e) {}
private def contains (s part : String) : Bool := (s.splitOn part).length > 1

private def actionBody (stx : Syntax) : CommandElabM LatexData := liftTermElabM do
  let e ← elabTerm stx none
  synthesizeSyntheticMVarsNoPostponing
  Meta.lambdaTelescope (← instantiateMVars e) fun _ body => runLatexPP body {}

run_cmd do
  let m ← present (← `(term| fun (E : Type) [NormedAddCommGroup E]
    (m n : NormedSpace ℂ E) (a : ℂ) (x : E) => @SMul.smul ℂ E m.toModule.toSMul a x))
  let n ← present (← `(term| fun (E : Type) [NormedAddCommGroup E]
    (m n : NormedSpace ℂ E) (a : ℂ) (x : E) => @SMul.smul ℂ E n.toModule.toSMul a x))
  for data in [m,n] do
    let t := data.latex.1
    unless contains t "NormedActions" && !contains t "is a normed vector space" && !data.isFallback do
      throwError "Compatible actions have the wrong sort or lost mathematical notation: {t}"
  unless m.latex.1 != n.latex.1 do
    throwError "Selecting different named actions collapsed the two formulas"
  let bareModule ← present (← `(term| fun (E : Type) [AddCommGroup E]
    (m n : Module ℂ E) (a : ℂ) (x : E) => @SMul.smul ℂ E m.toSMul a x))
  unless bareModule.isFallback do
    throwError "Arbitrary bare modules were silently treated as norm-compatible actions"
  let earlier ← actionBody (← `(term| fun (E : Type) [NormedAddCommGroup E]
    [m : NormedSpace ℂ E] [n : NormedSpace ℂ E] (a : ℂ) (x : E) =>
    @SMul.smul ℂ E m.toModule.toSMul a x))
  let later ← actionBody (← `(term| fun (E : Type) [NormedAddCommGroup E]
    [m : NormedSpace ℂ E] [n : NormedSpace ℂ E] (a : ℂ) (x : E) =>
    @SMul.smul ℂ E n.toModule.toSMul a x))
  unless !earlier.isFallback && !later.isFallback &&
      contains earlier.latex.1 "}_{m" && contains later.latex.1 "}_{n" do
    throwError "Two compatible implicit actions lost their selected names: {earlier.latex.1} / {later.latex.1}"
  let singleton ← actionBody (← `(term| fun (E : Type) [NormedAddCommGroup E]
    [m : NormedSpace ℂ E] (a : ℂ) (x : E) => @SMul.smul ℂ E m.toModule.toSMul a x))
  unless !singleton.isFallback && !contains singleton.latex.1 "}_{m" do
    throwError "The unique contextual compatible action lost ordinary notation: {singleton.latex.1}"
end CompatibleActionsTest
