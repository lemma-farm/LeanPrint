import LeanPrint.Compile
open Lean Meta Elab Command Term LeanTeX LeanPrint
namespace TemplateOperandCoverage

-- Repeated TEXT placeholders refer to one exact proof slot in the telescope.
@[tex_notation "T(@P@;@a@,@h@,@h@,@b@)"]
def selected (P : Prop) (a : Nat) (h : P) (b : Nat) : Nat := a + b

run_elab do
  let f := mkConst ``selected
  let info ← getConstInfo ``selected
  forallTelescope info.type fun raw _ => do
    let expression := mkAppN f raw
    let kinds ← getParamKinds expression
    -- Both vectors hide b: first by counting h, second by duplicating a.
    for (positions, template) in #[(#[0, 1, 2], "BAD(@0@,@1@,@2@)"),
        (#[0, 1, 1], "BAD(@0@,@1@,@2@)"), (#[0, 1, 3], "BAD(@0@,@1@)"),
        (#[0, 1, 3], "@0@2@1@")] do
      let bad : View := {kind := "template", tex := template, arity := 3,
        templateArguments := some positions}
      let rejected ← try
        let _ ← ((renderTemplateApplication bad f raw kinds).run {}).run' {}
        pure false
      catch _ => pure true
      unless rejected do throwError "Formal source positions masked omitted data b: {positions}"
    let some good := texNotation.getParam? (← getEnv) ``selected
      | throwError "Source-owned requested proof template missing"
    unless good.templateArguments == some #[0, 1, 2, 3] do
      throwError "Repeated text placeholder became duplicate formal metadata"
    let output ← ((renderTemplateApplication good f raw kinds).run {}).run' {}
    if output.isFallback then throwError "Valid requested proof slot was rejected"
    let text := output.render.1.plain
    unless (text.splitOn "h").length ≥ 3 do
      throwError "Repeated textual proof placeholder was erased: {text}"
end TemplateOperandCoverage
