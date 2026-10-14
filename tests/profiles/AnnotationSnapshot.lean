import LeanPrint.Registry

open Lean LeanPrint Elab Command

def beforeAnnotation (x : Nat) := x
def beforeNotation (x : Nat) := x

run_cmd do
  let before ← getEnv
  let snapshot := captureProfileSnapshot before
  elabCommand (← `(command| attribute [tex_name "LATER" names := ($(mkIdent `x):ident := "y")] beforeAnnotation))
  elabCommand (← `(command| attribute [tex_notation "LATER(@x@)"] beforeNotation))
  let later ← getEnv
  let currentName ← liftCoreM <| lookup ``beforeAnnotation
  unless currentName.map (·.tex) == some "LATER" do
    throwError "current annotation was not registered"
  let restored ← liftCoreM <| restoreProfileSnapshot later snapshot
  withEnv restored do
    unless (← liftCoreM <| lookup ``beforeAnnotation).isNone do
      throwError "later name annotation leaked into earlier snapshot"
    unless (← liftCoreM <| lookup ``beforeNotation).isNone do
      throwError "later notation annotation leaked into earlier snapshot"
    unless (← liftCoreM <| declarationParameterNames ``beforeAnnotation).isEmpty do
      throwError "later parameter aliases leaked into earlier snapshot"
  let annotated := captureProfileSnapshot later
  let restoredAnnotated ← liftCoreM <| restoreProfileSnapshot later annotated
  withEnv restoredAnnotated do
    unless (← liftCoreM <| lookup ``beforeAnnotation).map (·.tex) == some "LATER" do
      throwError "snapshot lost an existing name annotation"
    unless (← liftCoreM <| lookup ``beforeNotation).map (·.tex) == some "LATER(@0@)" do
      throwError "snapshot lost an existing notation annotation"
    unless (← liftCoreM <| declarationParameterNames ``beforeAnnotation) == #[(0, "y")] do
      throwError "snapshot lost an existing parameter alias"
