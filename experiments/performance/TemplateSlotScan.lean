import LeanTeX.Basic

/-! Compare the current template-slot check with two alternative scanners on
a saved, finalized declaration packet. This is an experiment; the
alternative scanners are not used by production code. Run with:

  LEAN_PATH=<repository build and pinned dependencies> lean --run \
    experiments/performance/TemplateSlotScan.lean \
    output/performance-final/declaration-0.json
-/

open Lean LeanTeX

private structure SlotScanState where
  afterAt : Bool := false
  digitsOnly : Bool := true
  sawChar : Bool := false
  found : Bool := false

private def linearSlot (text : String) : Bool :=
  let state := text.foldl (fun state char =>
    if state.found then state
    else if char == '@' then
      { afterAt := true, digitsOnly := true, sawChar := false,
        found := state.afterAt && state.digitsOnly && state.sawChar }
    else if state.afterAt then
      { afterAt := true, digitsOnly := state.digitsOnly && char.isDigit,
        sawChar := true, found := false }
    else state) ({} : SlotScanState)
  state.found

private def guardedSlot (text : String) : Bool :=
  if text.contains '@' then hasUnresolvedTemplateSlot text else false

private partial def mathStrings (j : Json) : Array String :=
  match j with
  | .obj fields => fields.toList.foldl (fun out (key, value) =>
      let out := if ["tex", "nameTex", "bindingTex", "componentsTex", "lhs"].contains key then
        match value with
        | .str text => out.push text
        | _ => out
      else out
      out ++ mathStrings value) #[]
  | .arr values => values.foldl (fun out value => out ++ mathStrings value) #[]
  | _ => #[]

private partial def findSlot (check : String → Bool) (j : Json) : Option String :=
  match j with
  | .obj fields => Id.run do
      for (key, value) in fields.toList do
        if ["tex", "nameTex", "bindingTex", "componentsTex", "lhs"].contains key then
          if let .str text := value then
            if check text then return some text
        if let some found := findSlot check value then return some found
      return none
  | .arr values => values.findSome? (findSlot check)
  | _ => none

private def milliseconds (start stop : Nat) : Float :=
  (stop - start).toFloat / 1000000.0

private def checker : Nat → String → Bool
  | 0 => hasUnresolvedTemplateSlot
  | 1 => guardedSlot
  | _ => linearSlot

private def order (round : Nat) : Array Nat :=
  match round % 3 with
  | 0 => #[0, 1, 2]
  | 1 => #[1, 2, 0]
  | _ => #[2, 0, 1]

private def sampleStrings (input : IO.Ref (Array String))
    (check : String → Bool) : IO (Nat × Float) := do
  let strings ← input.get
  let start ← IO.monoNanosNow
  let hits := strings.foldl (fun hits text => if check text then hits + 1 else hits) 0
  let stop ← IO.monoNanosNow
  return (hits, milliseconds start stop)

private def sampleTraversal (input : IO.Ref Json)
    (check : String → Bool) : IO (Bool × Float) := do
  let packet ← input.get
  let start ← IO.monoNanosNow
  let found := (findSlot check packet).isSome
  let stop ← IO.monoNanosNow
  return (found, milliseconds start stop)

def main (args : List String) : IO Unit := do
  let file := args.headD "output/performance-final/declaration-0.json"
  let .ok packet := Json.parse (← IO.FS.readFile file)
    | throw <| IO.userError "Could not parse packet JSON"
  let checks := #["", "@", "@@", "@1@", "@01@", "@1", "1@", "a@12@b",
    "@a@", "@12x@", "@1@@2@", "@@2@@", "é@12@", "@١@", "@１２@"]
  for case in checks do
    unless hasUnresolvedTemplateSlot case == linearSlot case &&
        hasUnresolvedTemplateSlot case == guardedSlot case do
      throw <| IO.userError s!"Scanner disagrees on {repr case}"
  let strings := mathStrings packet
  let bytes := strings.foldl (fun total text => total + text.utf8ByteSize) 0
  let repetitions := 30
  let stringsRef ← IO.mkRef strings
  let packetRef ← IO.mkRef packet
  let mut checkHits := #[0, 0, 0]
  let mut checkMs := #[0.0, 0.0, 0.0]
  for round in [:repetitions] do
    for variant in order round do
      let (hits, elapsed) ← sampleStrings stringsRef (checker variant)
      checkHits := checkHits.set! variant (checkHits[variant]! + hits)
      checkMs := checkMs.set! variant (checkMs[variant]! + elapsed)
  let mut traversalHits := #[0, 0, 0]
  let mut traversalMs := #[0.0, 0.0, 0.0]
  for round in [:repetitions] do
    for variant in order round do
      let (found, elapsed) ← sampleTraversal packetRef (checker variant)
      traversalHits := traversalHits.set! variant
        (traversalHits[variant]! + (if found then 1 else 0))
      traversalMs := traversalMs.set! variant (traversalMs[variant]! + elapsed)
  unless checkHits[0]! == checkHits[1]! && checkHits[1]! == checkHits[2]! &&
      traversalHits[0]! == traversalHits[1]! && traversalHits[1]! == traversalHits[2]! do
    throw <| IO.userError "Scanner changed saved-packet results"
  IO.println s!"mathStrings={strings.size} bytes={bytes} repetitions={repetitions}"
  IO.println s!"slotCheck: old={checkMs[0]!}ms guarded={checkMs[1]!}ms linear={checkMs[2]!}ms"
  IO.println s!"fullTraversal: old={traversalMs[0]!}ms guarded={traversalMs[1]!}ms linear={traversalMs[2]!}ms"
