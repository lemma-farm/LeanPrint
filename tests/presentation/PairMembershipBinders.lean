import LeanPrint.Presentation
import LeanPrint.Compiler

/-! A tuple membership introduces both witnesses, retaining their original IDs. -/
open Lean Meta Elab Command

namespace PairMembershipBinders

@[tex_name "S"] def admissible : Set ((ℝ → ℝ) × (ℝ → ℝ × ℝ)) := Set.univ

theorem leadingMembership :
    ∃ u : ℝ → ℝ, ∃ G : ℝ → ℝ × ℝ, (u, G) ∈ admissible ∧ u 0 = 0 := by
  exact ⟨fun _ => 0, fun _ => (0, 0), Set.mem_univ _, rfl⟩

theorem terminalMembership :
    ∃ u : ℝ → ℝ, ∃ G : ℝ → ℝ × ℝ, (u, G) ∈ admissible := by
  exact ⟨fun _ => 0, fun _ => (0, 0), Set.mem_univ _⟩

def repeated (u : ℝ → ℝ) (S : Set ((ℝ → ℝ) × (ℝ → ℝ))) (_h : (u, u) ∈ S) : Prop := True
def derived (u : ℝ → ℝ) (G : ℝ → ℝ × ℝ)
    (S : Set ((ℝ → ℝ) × (ℝ → ℝ × ℝ))) (_h : (fun x => u (x + 1), G) ∈ S) : Prop := True

run_elab do
  let result ← LeanPrint.Compiler.compileDeclaration {name := ``leadingMembership, occurrenceId := "pair-leading"}
  let .scope _ false bindings _ body _ _ := result.declaration.body
    | throwError "Pair witnesses lost their existential scope"
  unless bindings.size == 1 && bindings[0]!.id.isEmpty &&
      bindings[0]!.tex.contains "u" && bindings[0]!.tex.contains "G" &&
      bindings[0]!.tex.contains "\\in" do
    throwError "Tuple membership did not introduce both witnesses together"
  let sources := bindings[0]!.originalBinding.sources
  unless sources.size == 3 do throwError "Tuple binding lost its original witnesses or membership condition"
  let ids := sources.filterMap fun source => (source.getObjValAs? String "id").toOption
  unless ids.size == 2 && ids[0]! != ids[1]! do throwError "Tuple binding changed its two original identities"
  let .formula condition := body | throwError "Tuple compaction changed the remaining condition"
  unless condition.references.contains ids[0]! do throwError "The remaining condition lost its actual u reference"
  let terminal ← LeanPrint.Compiler.compileDeclaration {name := ``terminalMembership, occurrenceId := "pair-terminal"}
  let .scope _ false original _ terminalBody _ _ := terminal.declaration.body
    | throwError "Terminal membership lost its original existential scope"
  unless original.size == 2 && original.all (fun binding => !binding.id.isEmpty) do
    throwError "A terminal membership was absorbed without a remaining condition"
  let .formula _ := terminalBody | throwError "Terminal membership no longer retains its source formula"
  for name in [``repeated, ``derived] do
    forallTelescope (← getConstInfo name).type fun xs _ => do
      let condition ← inferType xs.back!
      let (presentation, _) ← ((MathPresentation.mathematicalRestrictionBinder condition).run {}).run {}
      unless presentation.isNone do throwError "A repeated or derived tuple receiver was compacted in {name}"

end PairMembershipBinders
