import LeanPrint.Export
import LeanPrint.Presentation

/-! Projection annotations follow the same explicit selection timing as other
presentation metadata. Lean does not allow attributes on structure fields;
select the owner after its separate projection annotations when those annotations
should appear in the owner schema. -/
namespace PrinterFieldSelection

@[tex "Before separate field annotation"]
structure Early where
  Dxu : Nat
  witness : Dxu = Dxu

attribute [tex_name "D_xu"] Early.Dxu

@[tex "After separate field annotation"]
structure Child extends Early where
  extra : Nat

structure Deferred where
  Dxv : Nat
  witness : Dxv = Dxv

attribute [tex_name "D_xv"] Deferred.Dxv
attribute [tex "Owner selected after field annotation"] Deferred

end PrinterFieldSelection

#render PrinterFieldSelection.Early as "Explicitly reselected after annotation"
#export_document pretty "output/acceptance/printer-field-selection.json" title "Field selection timing"
