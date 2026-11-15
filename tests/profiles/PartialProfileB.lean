import tests.profiles.PartialRegistry

open Lean LeanPrint
namespace PartialRules
@[partial_test 2000] def narrow : Rule := fun n => pure <|
  if n == 1 then some "narrow" else none

end PartialRules
