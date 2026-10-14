import LeanPrint.Mathematics
import LeanPrint.Export

open Lean Meta Elab Command

namespace StructuralExpansionTests

@[tex_expand] def HasCommonUpperBounds (a : ℝ) : Prop :=
  ∀ x : ℝ, ∃ y : ℝ, x ≤ y ∧ a ≤ y

@[tex_expand] def AllUpperBounds : Prop := HasCommonUpperBounds 0

structure OrderedData where
  threshold : ℝ
  bounds : HasCommonUpperBounds threshold

elab "#check_expanded_layout" : command => do
  liftTermElabM do
    let get (j : Json) (key : String) : TermElabM Json :=
      match j.getObjVal? key with | .ok v => pure v | .error e => throwError e
    let hasLayout (j : Json) (layout : String) : Bool :=
      (j.compress.splitOn ("\"layout\":\"" ++ layout ++ "\"")).length > 1
    let check (j : Json) : TermElabM Unit := do
      unless (← get j "kind") == toJson "forall" do
        throwError "Expanded predicate lost its universal binder: {j}"
      unless hasLayout j "binder" && hasLayout j "sequence" do
        throwError "Expanded predicate lost existential/conjunction layout: {j}"
    let (j, _) ← ((LeanPrint.expression (mkConst ``AllUpperBounds) false).run {}).run {}
    check j
    unless (← get j "expandedFrom") == toJson "StructuralExpansionTests.AllUpperBounds" do
      throwError "Expansion lost its original declaration: {j}"
    let (j, _) ← ((LeanPrint.declaration ``OrderedData).run {}).run {}
    let .ok fields := j.getObjValAs? (Array Json) "fields" | throwError "Missing structure fields"
    check (← get fields[1]! "type")
    let (suppressed, _) ← withOptions (LeanPrint.suppressExpansion.set · ``AllUpperBounds) <|
      ((LeanPrint.expression (mkConst ``AllUpperBounds) false).run {}).run {}
    unless (← get suppressed "kind") == toJson "const" do
      throwError "Expansion ignored suppression: {suppressed}"

#check_expanded_layout
set_option LeanPrint.compact true in
#check_expanded_layout

end StructuralExpansionTests
