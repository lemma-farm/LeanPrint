import LeanPrint.Export
import LeanPrint.Presentation

open Lean LeanTeX LeanPrint

@[tex_name "f"] def implicitFunction {α : Type} (x : α) := x
@[tex_name "u"] def unitFunction (_ : Unit) := 1
@[tex_name "p"] def proofFunction (_ : True) := 1

run_elab do
  let check (expression : Expr) (expected : String) := do
    let actual ← ((render expression).run {familySubscripts := false}).run' {}
    unless actual == expected do throwError "Expected {expected}, got {actual}"
  check (mkApp (mkConst ``implicitFunction) (mkConst ``Nat)) "f"
  check (mkApp (mkConst ``unitFunction) (mkConst ``Unit.unit)) "u()"
  check (mkApp (mkConst ``proofFunction) (mkConst ``True.intro)) "p"
