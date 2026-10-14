import LeanPrint.Mathematics

open Lean Meta Elab Command Term LeanTeX

namespace ConstructorLayout
structure Mixed where
  function : Nat → Nat
  value : Nat
structure Single where
  function : Nat → Nat
structure Scalars where
  first : Nat
  second : Nat

elab "#constructor_rows " term:term " separated " expected:num " contains " marker:str : command => do
  let tex ← runTermElabM fun _ => do
    let expression ← elabTerm term none
    synthesizeSyntheticMVarsNoPostponing
    let expression ← instantiateMVars expression
    return (← runLatexPP expression).render.1.plain
  let count := (tex.splitOn ":=\\\\&\\quad ").length - 1
  unless count == expected.getNat do
    throwError "Expected {expected.getNat} typed function-field boundaries, got {count}: {tex}"
  unless (tex.splitOn marker.getString).length > 1 do
    throwError "Lost expected function presentation {marker.getString}: {tex}"

#constructor_rows (Mixed.mk (fun x => x + 1) 2) separated 1 contains "\\mapsto"
#constructor_rows (Mixed.mk ((fun x => x + 1) : Nat → Nat) 2) separated 1 contains "\\mapsto"
#constructor_rows (Single.mk (fun x => x + 1)) separated 0 contains "\\mapsto"
#constructor_rows (Scalars.mk 1 2) separated 0 contains ":="
section
@[renders_as "F(#1)"] local notation "Fancy(" a ")" => fun x : Nat => x + a
#constructor_rows (Mixed.mk Fancy(1) 2) separated 1 contains "F(1)"
end
end ConstructorLayout
