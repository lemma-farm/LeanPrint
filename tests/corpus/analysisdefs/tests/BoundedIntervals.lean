import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Defs

/-! Source-level bounded quantifiers preserve the proposition and the placement
of constants. These tests quantify over arbitrary predicates, independently of
the PDE statements. Hypothesis proofs in the rewritten statements are unused. -/

example (P : ℝ → Prop) :
    (∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 8), P ε) ↔
      (∀ ε : ℝ, 0 < ε → ε < 1 / 8 → P ε) := by
  simp only [Set.mem_Ioo, and_imp]

example (P : ℝ → ℝ → Prop) :
    (∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 8), ∀ ρ ∈ Set.Ico (1 / 2 : ℝ) 1, P ε ρ) ↔
      (∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
        ∀ ρ : ℝ, 1 / 2 ≤ ρ → ρ < 1 → P ε ρ) := by
  simp only [Set.mem_Ioo, Set.mem_Ico, and_imp]

-- C may depend on η but cannot depend on ε or R in either presentation.
example (P : ℝ → ℝ → ℝ → ℝ → Prop) :
    (∀ η ∈ Set.Ioi (0 : ℝ), ∃ C : ℝ, 1 ≤ C ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 8),
        ∀ R ∈ Set.Ioc (1 / 2 : ℝ) 1, P η C ε R) ↔
      (∀ η : ℝ, 0 < η → ∃ C : ℝ, 1 ≤ C ∧
        ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
          ∀ R : ℝ, 1 / 2 < R → R ≤ 1 → P η C ε R) := by
  simp only [Set.mem_Ioi, Set.mem_Ioo, Set.mem_Ioc, and_imp]

example (critical : ℝ) (P : ℝ → Prop) :
    (∀ η ∈ Set.Ioi critical, P η) ↔ (∀ η : ℝ, critical < η → P η) := by
  simp only [Set.mem_Ioi]

-- A common existential witness stays outside the entire parameter interval.
example (P : ℝ → ℝ → Prop) :
    (∃ m : ℝ, 0 < m ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 8), P m ε) ↔
      (∃ m : ℝ, 0 < m ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 8 → P m ε) := by
  simp only [Set.mem_Ioo, and_imp]
