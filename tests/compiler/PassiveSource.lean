import LeanPrint.Source
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Basic.Real.Basic

set_option autoImplicit false

-- Capturing declarations must not annotate proof terms. These two tactics
-- previously failed when Source also installed explicit-type term elaborators.
theorem passive_positivity (x : ℝ) : 0 ≤ 2 * x ^ (2 : ℕ) := by
  positivity

theorem passive_cast (z : ℤ) (h : 0 ≤ z) : (z.toNat : ℝ) = (z : ℝ) := by
  exact_mod_cast Int.toNat_of_nonneg h

open Lean Elab Command in
run_elab do
  let spans := LeanPrint.authoredSpans.getState (← getEnv)
  for name in [``passive_positivity, ``passive_cast] do
    let some span := spans.find? (·.name == name)
      | throwError "Missing original source for {name}"
    unless span.source.contains "theorem" && span.source.contains ":= by" do
      throwError "Original declaration header or proof was lost"
