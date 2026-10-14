import LeanPrint.Compile

/-! An imported Lean theorem selected without a local authored source span.
Its module ownership must survive even though this file does not contain the
theorem's original source bytes. -/

#render Nat.add_comm as "Imported count symmetry"

#export_document plan "output/acceptance/heldout-imported-plan.json" title "Held-out imported source"
