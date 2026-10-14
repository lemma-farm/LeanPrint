import LeanPrint.Hooks

open Lean LeanPrint Elab Command

namespace ProfileTests

abbrev Label := Nat → String
unsafe def initLabel : IO (Hook Label) :=
  Hook.init { name := `profile_test, valueTypeName := ``Label }
@[init initLabel] opaque label : Hook Label

initialize saved : SimplePersistentEnvExtension (Array HookEntry) (Array HookEntry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun _ entry => entry
    addImportedFn := fun entries => (entries.flatMap id).back?.getD #[]
  }

def selected (env : Environment) : String :=
  ((label.entries env)[0]?.map fun entry => entry.value 0).getD "absent"

elab "#assert_profile " expected:str : command => do
  let actual := selected (← getEnv)
  unless actual == expected.getString do
    throwError "expected {expected.getString}, got {actual}"

end ProfileTests
