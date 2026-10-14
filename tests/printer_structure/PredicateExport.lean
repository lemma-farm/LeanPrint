import LeanPrint.Compile
import LeanPrint.Mathematics

namespace PredicateExport

section
set_option quotPrecheck false
@[renders_as "ALLNAT(#1)"] local notation "AllNat(" p ")" => ∀ n : Nat, p n

-- This declaration captures the same forallE notation kind, but its Int
-- quantifier does not match the authored Nat-only notation pattern.
@[tex "Unrelated captured notation"]
def scopedSet : Set Nat := {x | ∀ y : Int, y = 0 → x = 0 ∧ x = 1}

@[tex "Matching captured notation"]
def authoredSet : Set Nat := {x | AllNat(fun y => x = y)}
end

end PredicateExport

#export_document pretty "output/acceptance/predicate-export-raw.json" title "Captured predicate layout"
#export_document plan "output/acceptance/predicate-export-plan.json" title "Captured predicate layout"
