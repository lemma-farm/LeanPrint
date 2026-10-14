import LeanPrint.Export
import Lean.DeclarationRange

open Lean Elab Command LeanPrint

namespace LocalExposureTest

def operation (n : Nat) := n + 1
theorem equality (n : Nat) : operation n = n + 1 := rfl
structure Record where
  value : Nat
inductive Choice where
  | first
  | second
private def hidden := 1
axiom assumption : Nat

-- On-demand lookup must agree exactly with the old editor's registry, including
-- generated projections, constructors, private declarations and imported names.
run_cmd do
  liftTermElabM do
    let env ← getEnv
    let mut eager := env
    for (n, ci) in env.constants.map₂.toList do
      if ci matches .defnInfo _ | .thmInfo _ | .inductInfo _ then
        if (← findDeclarationRanges? n).isSome then
          eager := views.addEntry eager (`exposed ++ n, {kind := "exposed", tex := ""})
    let names := [``operation, ``equality, ``Record, ``Record.value, ``Record.mk,
      ``Choice, ``Choice.first, ``hidden, ``assumption, ``Nat, ``Nat.add]
    for n in names do
      let expected ← withEnv eager <| return (← lookup (`exposed ++ n)).isSome
      let actual ← withOptions (·.setBool `LeanPrint.exposeLocalDeclarations true) <| isExposed n
      unless expected == actual do throwError "Exposure mismatch for {n}"
      if (← isExposed n) then throwError "Local exposure must be opt-in: {n}"
    let selected := views.addEntry env (`exposed ++ ``Nat.add, {kind := "exposed", tex := ""})
    unless (← withEnv selected <| isExposed ``Nat.add) do
      throwError "Explicit document exposure must keep working without editor options"

end LocalExposureTest
