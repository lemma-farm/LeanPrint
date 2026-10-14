import LeanPrint.Core.Plan

/-! Shared edge cases for the native Manual, Blog, and Slides render probes. -/

namespace LeanPrintVerso.HostCases

open LeanPrint.Core

def emptyFallback : Formula :=
  { tex := "", leanFallback := some "empty_formula" }

def emptyEquation : Formula :=
  { tex := "", display := true,
    equation := some (EquationParts.mk
      { tex := "", leanFallback := some "empty_lhs" }
      { tex := "", leanFallback := some "empty_rhs" }) }

def namelessGroupedBinding : Binding :=
  { id := "grouped-pair", name := "",
    display := { tex := "x,y \\in X" }, type := { tex := "X" } }

def namelessGroupedScope : PlannedLogical :=
  LeanPrint.Core.planLogical <|
    .scope { kind := .universal } #[namelessGroupedBinding]
      (.formula { tex := "R(x,y)" })

private def plannedGroupPreserved : Bool :=
  namelessGroupedBinding.name.isEmpty &&
  match namelessGroupedScope with
  | .scope _ _ bindings _ _ _ _ =>
      bindings.size == 1 && bindings[0]!.id == "grouped-pair" &&
      bindings[0]!.formula.tex == "x,y \\in X"
  | _ => false

#guard plannedGroupPreserved

end LeanPrintVerso.HostCases
