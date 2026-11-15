import LeanPrint.Compile
import LeanPrint.Core.Decode

open Lean Elab Term LeanPrint LeanPrint.Compiler

-- Independent expectations: dependency closure includes a local let's value,
-- excludes unrelated locals, and never creates a kernel declaration.
run_elab do
  Meta.withLocalDeclD `unused (mkConst ``Nat) fun _ => do
    Meta.withLocalDeclD `x (mkConst ``Nat) fun x => do
      Meta.withLetDecl `y (mkConst ``Nat) x fun y => do
        let e ← Meta.mkEq y y
        let env ← getEnv
        let entries := localEntries.getState env
        let result ← compileProposition e "proof/claim"
        let original := result.declaration.original
        unless original.sourceKind == "open-proposition" && original.source.isNone &&
            original.definition.isNone && original.context.size == 2 do
          throwError "Open proposition provenance or dependency closure changed"
        unless original.context[0]!.id == x.fvarId!.name.toString &&
            original.context[1]!.id == y.fvarId!.name.toString &&
            original.context[1]!.value.isSome do
          throwError "Local identities, dependency order or let value lost"
        unless (← getEnv).find? `proof.claim |>.isNone do
          throwError "Presentation manufactured a declaration"
        unless (localEntries.getState (← getEnv)).size == entries.size do
          throwError "Presentation registered a document entry"
        let decoded ← ofExcept <| Core.decodePlan result.toJson
        unless decoded.toJson == result.toJson do throwError "Plan round trip failed"

run_elab do
  let result ← compileProposition (mkConst ``False) "unproved"
  unless result.declaration.original.sourceKind == "open-proposition" do
    throwError "An unproved proposition lost its status"

/-- error: Empty host occurrence identity -/
#guard_msgs in
run_elab do
  discard <| compileProposition (mkConst ``True) ""

/-- error: Expected a proposition -/
#guard_msgs in
run_elab do
  discard <| compileProposition (mkNatLit 3) "data"

/-- error: Proposition must be fully elaborated and contain no sorry -/
#guard_msgs in
run_elab do
  let e ← Meta.mkFreshExprMVar (mkSort .zero)
  discard <| compileProposition e "unfinished"

-- Shadowed names remain different bindings; quantifier order is structural.
run_elab do
  Meta.withLocalDeclD `x (mkConst ``Nat) fun outer => do
    Meta.withLocalDeclD `x (mkConst ``Nat) fun inner => do
      let e ← Meta.mkEq outer inner
      let result ← compileProposition e "shadowed"
      let context := result.declaration.original.context
      unless context.size == 2 && context[0]!.id != context[1]!.id do
        throwError "Shadowed local identities merged"

/-- error: Proposition context must be fully elaborated and contain no sorry -/
#guard_msgs in
run_elab do
  let value ← Meta.mkFreshExprMVar (mkConst ``Nat)
  Meta.withLetDecl `x (mkConst ``Nat) value fun x => do
    discard <| compileProposition (← Meta.mkEq x x) "unfinished-context"
