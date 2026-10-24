import LeanPrint.Compile
import LeanPrintVerso.TeXBody

open Lean LeanPrint Elab Term
open LeanPrintVerso.TeXBody

-- The public seam used by proof hosts: an unproved claim has native logical
-- presentation without a declaration heading or source declaration.
run_elab do
  let e ← Term.elabTerm (← `(∀ n : Nat, n = n)) (some (mkSort .zero))
  Term.synthesizeSyntheticMVarsNoPostponing
  let result ← Compiler.compileProposition e "proof/claim"
  match result.declaration.original.body with
  | .scope header bindings _ =>
    unless header.kind == .universal && bindings.size == 1 && bindings[0]!.name == "n" do
      throwError "Universal binder semantics changed"
  | _ => throwError "Quantified claim lost its logical scope"
  let fragment ← ofExcept <| renderStatement result.compilation.planned "proof/claim"
  let rendered ← ofExcept <| renderWithTrace result.compilation.planned
  let #[native] := rendered.statements | throwError "Expected one native statement"
  unless fragment.block.asString == native.block.asString do
    throwError "Statement lookup diverged from native rendering"
  let tex := fragment.block.asString
  unless tex.contains 'n' && (tex.splitOn "PrintHeading").length == 1 do
    throwError "Statement lost its variable or included declaration furniture"
  if (renderStatement result.compilation.planned "absent").isOk then
    throwError "Unknown selection must fail"

private def definitionPlan : Core.PlannedDocument := Core.plan {
  title := "", blocks := #[.declaration {
    id := "d", selectionKey := "d", title := "d", kind := .definition,
    body := .formula {tex := "1"}}] }
#guard !(renderStatement definitionPlan "d").isOk
#guard !(renderStatement definitionPlan "").isOk
