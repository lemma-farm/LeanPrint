import LeanPrint.Export
import LeanPrint.Presentation

/-! Batch manuscripts use their final global presentation context, including
projection annotations added after an owner was selected. Early, late and repeated
selections must agree. Frozen incremental contexts are tested separately in
`tests/presentation/DocumentGlobalPresentation.lean`. -/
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
