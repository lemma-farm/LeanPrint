import experiments.performance.PacketEquivalence

open Lean

/-- Compare two saved compiler JSON packets; fail with the first differing
path. This tool does not rewrite either packet or normalize presentation text. -/
def main (args : List String) : IO UInt32 := do
  let [before, after] := args | do
    IO.eprintln "Usage: lean --run experiments/performance/ComparePackets.lean BEFORE.json AFTER.json"
    return 2
  let left ← IO.ofExcept <| Json.parse (← IO.FS.readFile before)
  let right ← IO.ofExcept <| Json.parse (← IO.FS.readFile after)
  match LeanPrint.Performance.comparePackets left right with
  | .ok () =>
    IO.println s!"Equivalent modulo generated local identities: {before} / {after}"
    return 0
  | .error difference =>
    IO.eprintln s!"Packets differ: {difference}"
    return 1
