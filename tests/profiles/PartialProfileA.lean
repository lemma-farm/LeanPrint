import tests.profiles.PartialRegistry

open Lean LeanPrint
namespace PartialRules
@[partial_test] def broad : Rule := fun _ => pure (some "broad")
end PartialRules
