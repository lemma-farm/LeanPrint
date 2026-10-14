import LeanPrint.Compile

/-! Held-out source fixture for A21. It uses only Lean's basic finite types and
natural-number algebra; it does not import Mathlib, AnalysisDefs, or the PDE
corpus. The two selections of `sum_comm` intentionally have one declaration
identity and two document occurrence identities. -/

namespace HeldOut

/-- A finite choice whose second field depends on the first field's value. -/
structure IndexedChoice (n : Nat) where
  count : Nat
  pick : Fin (count + 1)
  assign : Fin n → Fin n

/-- Exchanging two finite counts preserves their sum. -/
theorem sum_comm (a b : Nat) : a + b = b + a := Nat.add_comm a b

/-- Every finite index lies below its bound. -/
theorem index_lt (n : Nat) (i : Fin n) : i.val < n := i.isLt

/-- String syntax is deliberately outside this mathematical presentation profile. -/
def unfamiliarLabel : String := "x_<&>"

end HeldOut

tex_section "Finite data"
#render HeldOut.IndexedChoice as "Dependent finite choice"
#render HeldOut.sum_comm as "First count symmetry"
#render HeldOut.index_lt as "Index bound"

tex_section "Repeated selection and fallback"
#render HeldOut.sum_comm as "Second count symmetry"
#render HeldOut.unfamiliarLabel as "Unfamiliar literal"

#export_document plan "output/acceptance/heldout-plan.json" title "Held-out finite mathematics"
#export_document plan reference "output/acceptance/heldout-reference-plan.json" title "Held-out exact source"
