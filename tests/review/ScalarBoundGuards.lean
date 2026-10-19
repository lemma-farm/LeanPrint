import LeanPrint.Presentation
import LeanPrint.Export

/-! Scalar parameter bounds require a literal, canonical instances, and one target. -/
open Lean Meta Elab Command

namespace ScalarBoundGuards

def realLower (x : ℝ) (_h : 1 < x) : Prop := True
def realClosedLower (x : ℝ) (_h : 1 ≤ x) : Prop := True
def realUpper (x : ℝ) (_h : x < 7) : Prop := True
def realClosedUpper (x : ℝ) (_h : x ≤ 7) : Prop := True
def natLower (d : ℕ) (_h : 3 ≤ d) : Prop := True
def natUpper (d : ℕ) (_h : d < 7) : Prop := True
def twoParameters (x y : ℝ) (_h : x < y) : Prop := True
def compoundReceiver (x : ℝ) (_h : 1 < x + 1) : Prop := True
def closedExpression (x : ℝ) (_h : Real.pi < x) : Prop := True
def annotatedBound (x : ℝ) (_h : (1 : ℝ) < x) : Prop := True
def customRealOrder (x : ℝ) (order : LE ℝ) (_h : @LE.le ℝ order 1 x) : Prop := True
def customNatOrder (x : ℕ) (order : LE ℕ) (_h : @LE.le ℕ order 3 x) : Prop := True
@[instance_reducible] def nonstandardOne : OfNat ℝ 1 := ⟨2⟩
@[instance_reducible] def nonstandardThree : OfNat ℕ 3 := ⟨4⟩
def customRealNumeral (x : ℝ)
    (_h : @LT.lt ℝ inferInstance (@OfNat.ofNat ℝ 1 nonstandardOne) x) : Prop := True
def customNatNumeral (x : ℕ)
    (_h : @LE.le ℕ inferInstance (@OfNat.ofNat ℕ 3 nonstandardThree) x) : Prop := True
def twoBounds (x : ℝ) (_h₁ : 1 < x) (_h₂ : x < 7) : Prop := True
def separateBounds (x y : ℝ) (_hx : 1 < x) (_hy : 0 < y) : Prop := True
def mixedRestrictions (K : Set ℝ) (x : ℝ)
    (_hc : IsCompact K) (_hm : x ∈ K) (_hx : 1 < x) : Prop := True
def membershipAndBound (x : ℝ) (_hm : x ∈ Set.Icc 0 1) (_hx : 0 < x) : Prop := True
def selfMembership (x : ℝ) (_h : x ∈ ({x} : Set ℝ)) : Prop := True

private def check (name : Name) (expected : Option String) : TermElabM Unit := do
  forallTelescope (← getConstInfo name).type fun xs _ => do
    let condition ← inferType xs.back!
    let (presentation, _) ← ((MathPresentation.mathematicalRestrictionBinder condition).run {}).run {}
    let replacement := presentation.bind (·.replacement)
    match expected with
    | none => unless replacement.isNone do throwError "Unsafe scalar bound was compacted in {name}"
    | some expected =>
      let some shown := replacement | throwError "Scalar restriction was not recognized in {name}"
      unless presentation.any (fun p => p.binder == xs[0]!.fvarId!) && shown.plain.contains expected do
        throwError "Scalar bound changed its identity or domain in {name}: {shown.plain}"

private def grouping (name : Name) : TermElabM String := do
  forallTelescope (← getConstInfo name).type fun xs _ => do
    let (groups, _) ← ((MathPresentation.boundedGroups (xs.map (·, false))).run {}).run {}
    return String.intercalate " | " (groups.toList.map (·.tex.plain))

run_elab do
  check ``realLower (some "x\\in (1,\\infty)")
  check ``realClosedLower (some "x\\in [1,\\infty)")
  check ``realUpper (some "x\\in (-\\infty,7)")
  check ``realClosedUpper (some "x\\in (-\\infty,7]")
  check ``natLower (some "d\\in \\mathbb{N}\\text{ with }d \\geq 3")
  check ``natUpper (some "d\\in \\mathbb{N}\\text{ with }d < 7")
  for name in [``twoParameters, ``compoundReceiver, ``closedExpression, ``annotatedBound,
      ``customRealOrder, ``customNatOrder, ``customRealNumeral, ``customNatNumeral] do
    check name none
  check ``selfMembership none
  let multiple ← grouping ``twoBounds
  unless multiple.contains "1 < x < 7" && !multiple.contains "\\in (1,\\infty)" do
    throwError "One of two scalar bounds was overwritten: {multiple}"
  let separate ← grouping ``separateBounds
  unless separate.contains "x\\in (1,\\infty)" && separate.contains "y\\in \\mathbb R_{>0}" do
    throwError "Separate scalar bounds were not attached to their own variables: {separate}"
  let mixed ← grouping ``mixedRestrictions
  unless mixed.contains "K\\text{ is compact}" && mixed.contains "\\in K" &&
      mixed.contains "1 < x" && !mixed.contains "x\\in (1,\\infty)" do
    throwError "Scalar compaction displaced mixed compactness or membership formatting: {mixed}"
  let membership ← grouping ``membershipAndBound
  unless membership.contains "\\in [0,1]" && membership.contains "0 < x" &&
      !membership.contains "x\\in (0,\\infty)" && !membership.contains "\\mathbb R_{>0}" do
    throwError "Scalar compaction displaced the existing membership domain: {membership}"

section
attribute [local tex_name "K"] Real
attribute [local tex_name "N"] Nat
run_elab do
  check ``realLower none
  check ``natLower none
end

section
attribute [local tex_name "Numeral"] OfNat.ofNat
run_elab check ``realLower none
end

run_elab do
  check ``realLower (some "x\\in (1,\\infty)")
  check ``natLower (some "d\\in \\mathbb{N}\\text{ with }d \\geq 3")

end ScalarBoundGuards
