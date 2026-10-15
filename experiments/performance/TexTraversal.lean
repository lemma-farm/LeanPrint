import LeanTeX.Defs

/-! Opt-in traversal microbenchmark. Run with `lean --run` in the repository's
build environment. Both implementations traverse the same retained tree; tree
construction, imports and output formatting are outside the timed interval.
The intercalated case uses the production constructor's actual left-spine shape.
Right and balanced associations expose sensitivity to composition order.
Results measure traversal alone, not end-to-end declaration extraction. -/

open Lean LeanTeX

namespace TexTraversalBenchmark

-- Preserve the pre-optimization code here as the benchmark baseline.
private def oldPlain : Tex → String
  | .text s => s
  | .append a b => oldPlain a ++ oldPlain b
  | .reference _ body => oldPlain body
  | .fallback _ presentation => presentation

private def oldSources : Tex → Array String
  | .text _ => #[]
  | .append a b => oldSources a ++ oldSources b
  | .reference _ body => oldSources body
  | .fallback source _ => #[source]

private def leaf (i : Nat) : Tex :=
  .reference { identity := .constant `Traversal.δ, occurrence := i }
    (.append (.text s!"x_{i}=") (.fallback s!"source {i}" s!"⟨α,{i}⟩"))

private def balanced : Nat → Nat → Tex
  | 0, start => leaf start
  | depth + 1, start => .append (balanced depth start)
      (.append (.text ",") (balanced depth (start + 2 ^ depth)))

private def sample (tree : IO.Ref Tex) (f : Tex → α) (size : α → Nat) :
    IO (Nat × Float) := do
  -- Reading the immutable input through IO prevents loop-invariant hoisting.
  let input ← tree.get
  let start ← IO.monoNanosNow
  let result := f input
  let count := size result
  let stop ← IO.monoNanosNow
  return (count, (stop - start).toFloat / 1000000.0)

private def compare (shape : String) (tree : Tex) : IO Json := do
  unless oldPlain tree == tree.plain && oldSources tree == tree.fallbackSources do
    throw <| IO.userError s!"Traversal outputs disagree for {shape}"
  let input ← IO.mkRef tree
  let mut samples := #[]
  for _ in [:7] do
    let (bytes, beforePlain) ← sample input oldPlain String.utf8ByteSize
    let (_, afterPlain) ← sample input Tex.plain String.utf8ByteSize
    let (sources, beforeSources) ← sample input oldSources Array.size
    let (_, afterSources) ← sample input Tex.fallbackSources Array.size
    samples := samples.push <| Json.mkObj [
      ("bytes", toJson bytes), ("sources", toJson sources),
      ("oldPlainMs", toJson beforePlain), ("newPlainMs", toJson afterPlain),
      ("oldSourcesMs", toJson beforeSources), ("newSourcesMs", toJson afterSources)]
  return Json.mkObj [("shape", toJson shape), ("samples", toJson samples)]

end TexTraversalBenchmark

def main (args : List String) : IO Unit := do
  let depth := (args.head?.bind String.toNat?).getD 13
  if depth > 16 then throw <| IO.userError "Choose a depth at most 16"
  let leaves := ((List.range (2 ^ depth)).map TexTraversalBenchmark.leaf).toArray
  let right := leaves.toList.foldr
    (fun item rest => if rest.isNone then some item else
      some (.append item (.append (.text ",") rest.get!))) none |>.getD (.text "")
  let mut results := #[]
  for (shape, tree) in #[
      ("intercalated", Tex.intercalate "," leaves),
      ("right", right),
      ("balanced", TexTraversalBenchmark.balanced depth 0)] do
    results := results.push (← TexTraversalBenchmark.compare shape tree)
  IO.println <| (Json.mkObj [("toolchain", toJson Lean.versionString),
    ("leaves", toJson leaves.size), ("results", toJson results)]).pretty
