import tests.profiles.Registry

open Lean ProfileTests

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let a ← importModules (loadExts := true) #[{ module := `tests.profiles.ProfileA }] {}
  unless selected a == "A" do
    throw (IO.userError "profile A failed to import")
  enableInitializersExecution
  let b ← importModules (loadExts := true) #[{ module := `tests.profiles.ProfileB }] {}
  unless selected b == "B" do
    throw (IO.userError "profile B failed to import")
  unless selected a == "A" do
    throw (IO.userError "importing B mutated captured environment A")
  enableInitializersExecution
  let empty ← importModules (loadExts := true) #[{ module := `tests.profiles.Registry }] {}
  unless selected empty == "absent" do
    throw (IO.userError "a profile leaked into an independently loaded environment")
  enableInitializersExecution
  let aAgain ← importModules (loadExts := true) #[{ module := `tests.profiles.ProfileA }] {}
  unless selected aAgain == "A" do
    throw (IO.userError "process import history changed profile resolution")
  IO.println "Profile isolation: A, B, captured A, empty, A again passed"
