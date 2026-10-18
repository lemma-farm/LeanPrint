import LeanPrint.Mathematics
import LeanPrint.Export

/-! Compactness may qualify only the exact set introduced by the binder. -/
open Lean Meta Elab Command

namespace CompactBinderIdentity

def compactImage (f : ℝ → Set ℝ) (_h : IsCompact (f 0)) : Prop := True
def compactSuperset (L : Set ℝ) (K : Set ℝ) (_h : IsCompact K) (_hL : L ⊆ K) : Prop := True
def compactSubset (L : Set ℝ) (K : Set ℝ) (_h : IsCompact K) (_hL : K ⊆ L) : Prop := True
def compactMember (family : Set (Set ℝ)) (U K : Set ℝ)
    (_hm : K ∈ family) (_hc : IsCompact K) (_hU : K ⊆ U) : Prop := True
def dependentCompact (K : Set ℝ) (h : IsCompact K) (_hh : h = h) : Prop := True

private def grouping (name : Name) : TermElabM String := do
  let type := (← getConstInfo name).type
  forallTelescope type fun xs _ => do
    -- Only the final set is introduced in the subset examples; L is ambient.
    let xs := if name == ``compactMember then xs.extract 2 xs.size
      else if name == ``compactSuperset || name == ``compactSubset then xs.extract 1 xs.size else xs
    let mut bound := #[]
    for i in [:xs.size] do
      let dependent ← (xs.extract (i + 1) xs.size).anyM fun later =>
        return (← inferType later).containsFVar xs[i]!.fvarId!
      bound := bound.push (xs[i]!, dependent)
    let (groups, _) ← ((MathPresentation.boundedGroups bound).run {}).run {}
    return String.intercalate " | " (groups.toList.map (·.tex.plain))

run_elab do
  let image ← grouping ``compactImage
  unless image.contains "\\text{ with }" && image.contains "is compact" do
    throwError "Image compactness lost its actual receiver: {image}"
  if image.contains "\\text{compact }f" then
    throwError "Compact image was incorrectly presented as a compact function: {image}"
  let superset ← grouping ``compactSuperset
  unless superset.contains "\\text{compact }K" && superset.contains "\\text{ with }" &&
      superset.contains "L \\subseteq K" do
    throwError "Compactness moved from K to its subset L: {superset}"
  let subset ← grouping ``compactSubset
  unless subset.contains "\\text{compact }K \\subseteq L" do
    throwError "A genuine compact-subset binder no longer compacts: {subset}"
  let member ← grouping ``compactMember
  unless member.contains "family" && member.contains "\\in" && member.contains "K \\subseteq U" do
    throwError "Compact-subset abbreviation erased an earlier membership restriction: {member}"
  let dependent ← grouping ``dependentCompact
  unless dependent.isEmpty do
    throwError "A dependent compactness proof was absorbed into its set binder: {dependent}"

end CompactBinderIdentity
