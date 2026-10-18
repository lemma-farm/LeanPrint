import LeanPrint.Mathematics
import LeanPrint.Export

open Lean Meta Elab Command

namespace AliasCollision

namespace NamedTarget
@[tex_name "G"] def f (x : ℕ) := x + 1
end NamedTarget

namespace NamedAlias
@[tex_name "F"] def f (x : ℕ) := NamedTarget.f x
end NamedAlias

namespace ShiftTarget
@[tex_name "f"] def f (x : ℕ) := x * 2
end ShiftTarget

namespace ShiftAlias
@[tex_name "f"] def f (x : ℕ) := ShiftTarget.f (x + 1)
end ShiftAlias

namespace TemplateTarget
@[tex_notation "T(@a@)"] def f (a : ℕ) {b : ℕ} := a + b
end TemplateTarget

namespace TemplateAlias
@[tex_notation "T(@b@)"] def f {a : ℕ} (b : ℕ) := @TemplateTarget.f a b
end TemplateAlias

run_cmd liftTermElabM do
  let check (name : Name) (expectedLeft expectedRight : String) : Term.TermElabM Unit := do
    let info ← getConstInfoDefn name
    let (definition, _) ← ((LeanPrint.definitionBody (mkConst name) info.value).run {}).run {}
    let .ok lhs := definition.getObjValAs? String "lhs" | throwError "Missing alias lhs"
    let .ok body := definition.getObjVal? "body" | throwError "Missing alias body"
    let .ok rhs := body.getObjValAs? String "tex" | throwError "Missing alias RHS"
    unless lhs == expectedLeft && rhs == expectedRight do
      throwError "Alias {name}: expected {expectedLeft} := {expectedRight}; got {lhs} := {rhs}"
  check ``NamedAlias.f "F(x)" "G(x)"
  check ``ShiftAlias.f "f(x)" "f(x + 1)"

  -- These forward exactly the same Lean arguments and have identical template
  -- text. Only the selected argument positions distinguish their notation.
  let some left ← LeanPrint.lookup ``TemplateAlias.f | throwError "Missing alias template"
  let some right ← LeanPrint.lookup ``TemplateTarget.f | throwError "Missing target template"
  unless left.tex == right.tex && left.templateArguments == some #[1] &&
      right.templateArguments == some #[0] do
    throwError "The argument-position negative control does not exercise equal template text"
  check ``TemplateAlias.f "T(b)" "T(a)"

end AliasCollision
