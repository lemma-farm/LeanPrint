import LeanPrint.Compile

/-! Declaration-owned notation must work without importing the Mathlib profile.
Exercise the public host compiler, including nested applications, semantic
navigation, and the selection-time lifetime of a local override. -/
open Lean Elab Command LeanPrint LeanPrint.Compiler

namespace CoreAnnotations

@[tex_notation r"s(@n@)"] def nextScale (n : Nat) : Nat := n + 1
@[tex_name "a"] def initialScale : Nat := 0

theorem advances (n : Nat) : n ≤ nextScale n := Nat.le_succ n
theorem twice (n : Nat) : n ≤ nextScale (nextScale n) := by
  exact Nat.le_trans (Nat.le_succ n) (Nat.le_succ (nextScale n))
theorem named : initialScale = initialScale := rfl

private partial def conclusion : Core.Logical → Core.Formula
  | .formula formula => formula
  | .scope _ _ body | .assumption _ _ _ body | .letBindings _ body => conclusion body
  | .group _ _ _ => default

private partial def referenceCount (name : String) : Core.MathFragment → Nat
  | .text _ | .fallback _ _ => 0
  | .group children => (children.map (referenceCount name)).foldl (· + ·) 0
  | .reference target children =>
    (if target.declaration == some name then 1 else 0) +
      (children.map (referenceCount name)).foldl (· + ·) 0

run_elab do
  for (name, tex, occurrences) in #[
      (``advances, "n \\leq s(n)", 1),
      (``twice, "n \\leq s(s(n))", 2)] do
    let compiled ← compileDeclaration { name, occurrenceId := name.toString }
    let formula := conclusion compiled.declaration.original.body
    unless formula.tex == tex && formula.leanFallback.isNone do
      throwError "Core annotation was lost: {formula.tex}"
    unless (formula.fragments.map (referenceCount (``nextScale).toString)).foldl (· + ·) 0 == occurrences do
      throwError "Annotated applications lost semantic navigation"
    let .scope _ bindings _ := compiled.declaration.original.body
      | throwError "Expected the original universal scope"
    unless bindings.any (fun b => b.display.tex == "n \\in \\mathbb{N}") do
      throwError "Core natural-number binding lost mathematical membership"
  let compiled ← compileDeclaration { name := ``named, occurrenceId := "named" }
  unless (conclusion compiled.declaration.original.body).tex == "a = a" do
    throwError "Core symbol annotation was lost"

elab "#check_core_annotation_snapshot" : command => do
  let snapshot ← liftCoreM <| capture #[{ name := ``twice, occurrenceId := "captured" }]
  let original ← liftTermElabM <| compile snapshot
  elabCommand (← `(command| attribute [local tex_notation r"t(@n@)"] nextScale))
  let saved ← liftTermElabM <| compile snapshot
  let some originalDecl := original.declaration? "captured"
    | throwError "Original occurrence is missing"
  let some savedDecl := saved.declaration? "captured"
    | throwError "Saved occurrence is missing"
  -- Fresh elaboration assigns fresh local binder identities. Compare the
  -- captured notation and stable declaration targets, not incidental IDs.
  let before := conclusion originalDecl.original.body
  let after := conclusion savedDecl.original.body
  unless before.tex == "n \\leq s(s(n))" && after.tex == before.tex &&
      (after.fragments.map (referenceCount (``nextScale).toString)).foldl (· + ·) 0 == 2 do
    throwError "A late local notation leaked into a captured selection"
  let current ← liftTermElabM <| compileDeclaration { name := ``twice, occurrenceId := "current" }
  unless (conclusion current.declaration.original.body).tex == "n \\leq t(t(n))" do
    throwError "Current local notation did not override the declaration annotation"

#check_core_annotation_snapshot

end CoreAnnotations
