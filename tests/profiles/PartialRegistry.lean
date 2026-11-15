import LeanPrint.Hooks

open Lean LeanPrint
namespace PartialRules
abbrev Rule := Nat → CoreM (Option String)
unsafe def initRule : IO (Hook Rule) :=
  Hook.init {name := `partial_test, valueTypeName := ``Rule}
@[init initRule] opaque rules : Hook Rule

end PartialRules
