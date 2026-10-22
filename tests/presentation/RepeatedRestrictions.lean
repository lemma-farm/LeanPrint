import LeanPrint.Presentation
import LeanPrint.Compiler
import LeanPrint.Core.Decode

open Lean Elab Command LeanPrint
open scoped NNReal

namespace RepeatedRestrictions
opaque conclusion : ℝ≥0 → Prop

opaque naturalConclusion : Nat → Prop
def naturalBounds : Prop := ∃ n : Nat, 1 < n ∧ n < 10 ∧ naturalConclusion n

def bounded : Prop := ∃ γ : ℝ≥0, 0 < γ ∧ γ ≤ 1 ∧ conclusion γ
def member (s : Set ℝ≥0) : Prop := ∃ γ ∈ s, 0 < γ ∧ γ ≤ 1 ∧ conclusion γ

private def check (name : Name) (membership : Bool) : Term.TermElabM Unit := do
  let result ← Compiler.compileDeclaration {name, occurrenceId := name.toString}
  let .scope _ false bindings _ body _ _ := result.declaration.displayBody
    | throwError "Restrictions lost their existential scope"
  unless bindings.size == 1 do throwError "Restriction changed witness count"
  let binding := bindings[0]!
  unless (binding.tex.splitOn "\\text{ with }").length == 2 &&
      (binding.tex.splitOn "\\text{ and }").length == 2 do
    throwError "Expected one introductory with and a conjunction: {binding.tex}"
  if membership && !binding.tex.contains "\\in s" then throwError "Lost membership domain"
  unless binding.originalBinding.sources.size == (if membership then 3 else 2) do
    throwError "Lost restriction evidence"
  let .formula f := body | throwError "Lost conclusion"
  unless f.references.contains binding.id do throwError "Conclusion lost witness identity"
  unless !binding.formula.fragments.isEmpty do throwError "Lost navigation fragments"
  discard <| ofExcept <| Core.decodePlan result.compilation.toJson

run_elab do
  check ``bounded false
  check ``member true
  check ``naturalBounds false

end RepeatedRestrictions
