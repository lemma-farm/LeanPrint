import tests.profiles.ProfileA
import tests.profiles.ProfileB

open Lean LeanPrint Elab Command ProfileTests

-- Deterministic tie: the later imported profile wins, but both remain visible.
#assert_profile "B"
run_cmd do
  unless (← liftCoreM label.getAll).size == 2 do
    throwError "both imported callbacks must coexist"
  let env ← getEnv
  let restored ← liftCoreM <| label.restore env (saved.getState env)
  unless selected restored == "A local saved" do
    throwError "serialized snapshot did not restore an imported local callback"
  unless selected env == "B" do
    throwError "restoring a snapshot mutated the original environment"

section
  attribute [local profile_test 2000] profileA
  #assert_profile "A"
  -- Priority takes precedence over a later registration.
  attribute [local profile_test 1500] profileB
  #assert_profile "A"
end
#assert_profile "B"

section
  open scoped ScopedProfileA
  #assert_profile "scoped A"
end
#assert_profile "B"

def localLabel : Label := fun _ => "local"

section
run_cmd do
  let captured ← getEnv
  elabCommand (← `(command| attribute [local profile_test 4000] localLabel))
  unless selected (← getEnv) == "local" do
    throwError "local registration did not apply"
  unless selected captured == "B" do
    throwError "later registration changed a captured environment"
  withEnv captured do
    let some callback ← liftCoreM label.get | throwError "captured callback missing"
    unless callback 0 == "B" do
      throwError "request did not resolve against its captured environment"
end
#assert_profile "B"

-- This is checked at registration, not deferred until the callback is used.
/-- error: unexpected type at 'wrongType', `ProfileTests.Label` expected -/
#guard_msgs in
@[profile_test] def wrongType : Nat := 0
