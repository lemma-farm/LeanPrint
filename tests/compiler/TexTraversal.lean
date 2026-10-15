import LeanTeX.Defs

open Lean LeanTeX

namespace TexTraversal

private def reference (i : Nat) (body : Tex) : Tex :=
  .reference { identity := .constant `Traversal.δ, occurrence := i } body

private def leaf (i : Nat) : Tex :=
  reference (2 * i) <| .append (.text s!"λ_{i}=")
    (reference (2 * i + 1) (.fallback s!"source {i % 7}" s!"⟨𝕂,{i}⟩;"))

private def balanced : Nat → Nat → Tex
  | 0, start => leaf start
  | depth + 1, start => .append (balanced depth start)
      (balanced depth (start + 2 ^ depth))

private def check (label : String) (tree : Tex) (text : String)
    (sources : Array String) : IO Unit := do
  unless tree.plain == text do
    throw <| IO.userError s!"{label}: incorrect terminal text"
  unless tree.fallbackSources == sources do
    throw <| IO.userError s!"{label}: source occurrences lost or reordered"

def checks : IO Unit := do
  -- The terminal projection must use presentation, not source, and retain
  -- duplicate/empty fallback evidence across nested reference boundaries.
  check "mixed leaves"
    (reference 0 (.append (.fallback "" "α") (.append (.text "")
      (reference 1 (.append (.fallback "same" "β") (.fallback "same" "γ"))))))
    "αβγ" #["", "same", "same"]
  check "no fallback" (reference 0 (.append (.text "") (.text "∀ ε > 0")))
    "∀ ε > 0" #[]
  -- Expected text/evidence are specified from the sequence, independently of
  -- each tree's association and of the traversal under test.
  let count := 8192
  let indices := List.range count
  let expected := String.join (indices.map fun i => s!"λ_{i}=⟨𝕂,{i}⟩;")
  let sources := (indices.map fun i => s!"source {i % 7}").toArray
  check "left spine" (indices.foldl (fun tree i => .append tree (leaf i)) (.text ""))
    expected sources
  check "right spine" (indices.foldr (fun i tree => .append (leaf i) tree) (.text ""))
    expected sources
  check "balanced" (balanced 13 0) expected sources

end TexTraversal

#eval TexTraversal.checks
