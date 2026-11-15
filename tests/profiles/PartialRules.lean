import tests.profiles.PartialProfileA
import tests.profiles.PartialProfileB

open Lean LeanPrint Elab Command
namespace PartialRules

run_cmd do
  unless (← liftCoreM <| rules.firstSomeM (· 1)) == some "narrow" do
    throwError "Partial rules ignored priority"
  unless (← liftCoreM <| rules.firstSomeM (· 2)) == some "broad" do
    throwError "A declining rule suppressed another profile"
  let some override ← liftCoreM rules.get | throwError "Missing override"
  unless (← liftCoreM <| override 2).isNone do
    throwError "Whole-policy override changed semantics"

section
  attribute [local partial_test 4000] broad
  run_cmd do
    unless (← liftCoreM <| rules.firstSomeM (· 1)) == some "broad" do
      throwError "Local partial-rule priority ignored"
end
run_cmd do
  unless (← liftCoreM <| rules.firstSomeM (· 1)) == some "narrow" do
    throwError "Local partial-rule registration escaped its scope"
  let environment ← getEnv
  let captured := rules.snapshot environment
  let restored ← liftCoreM <| rules.restore environment captured
  withEnv restored do
    unless (← liftCoreM <| rules.firstSomeM (· 2)) == some "broad" do
      throwError "Restored partial rules did not fall through"

@[partial_test 3000] def broken : Rule := fun _ => throwError "rule failure"
/-- error: rule failure -/
#guard_msgs in
run_cmd do
  discard <| liftCoreM <| rules.firstSomeM (· 2)
end PartialRules
