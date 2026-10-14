import LeanPrint.Notation

open Lean Elab Command Term Meta LeanPrint LeanTeX

-- Both rules have the same expression kind. The higher-priority rule fails on
-- `Nat.succ 0`; the lower one must still match and keep its own presentation.
@[renders_as "TWO" (priority := 2000)]
local notation "twoMarker" => Nat.succ (Nat.succ 0)

@[renders_as "ONE" (priority := 1000)]
local notation "oneMarker" => Nat.succ 0

run_elab do
  let first ← elabTerm (← `(term| Nat.succ 0)) none
  let other ← elabTerm (← `(term| Nat.succ (Nat.succ (Nat.succ 0)))) none
  synthesizeSyntheticMVarsNoPostponing
  let first ← instantiateMVars first
  let other ← instantiateMVars other
  let (found, rendered, unrelated) ← ((do
    let found ← hasMatchingNotation first
    let rendered ← nativeNotationPrinter first
    let unrelated ← hasMatchingNotation other
    return (found, rendered.render.1.plain, unrelated) : LatexPrinterM _).run {}).run' {}
  unless found && rendered == "ONE" && !unrelated do
    throwError "Typed notation applicability lost priority fallthrough or claimed an unrelated same-kind term: {rendered}"
