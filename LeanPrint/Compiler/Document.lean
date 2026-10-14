import LeanPrint.Bridge.Legacy
import LeanPrint.Core.Plan

/-! Checked compilation shared by embedded selections and batch document export.
The schema-2 ingress is a temporary internal extraction bridge; consumers use
the typed document and plan rather than inspecting that payload. -/
namespace LeanPrint.Compiler
open Lean

/-- A typed source document paired with its validated presentation plan. -/
structure Compilation where
  document : Core.Document
  planned : Core.PlannedDocument

/-- Validate source evidence, compile shared presentation choices, then check
the emitted occurrences and complete selection accounting. No I/O is performed. -/
def compileDocument (document : Core.Document) (policy : Core.Policy := {}) :
    Except String Compilation := do
  Core.validate document
  let planned := Core.plan document policy
  Core.validatePlannedDocument planned
  unless planned.coverage.accountingComplete do
    throw "Presentation selection coverage is incomplete"
  return { document, planned }

def Compilation.declarations (result : Compilation) : Array Core.PlannedDeclaration :=
  result.planned.blocks.flatMap Core.PlannedBlock.declarations

/-- Look up a host selection identity independently of Lean declaration names
and the planner's structural occurrence addresses. -/
def Compilation.declaration? (result : Compilation) (occurrenceId : String) :
    Option Core.PlannedDeclaration :=
  result.declarations.find? (·.original.selectionKey == occurrenceId)

/-- Canonical schema-3/version-2 plan for shared browser and document consumers. -/
def Compilation.toJson (result : Compilation) : Json := result.planned.toJson

instance : ToJson Compilation := ⟨Compilation.toJson⟩

/-- Compatibility ingress used by existing batch commands. -/
def compileLegacyDocument (legacy : Json) (policy : Core.Policy := {}) :
    Except String Compilation := do
  compileDocument (← Bridge.Legacy.anyDocument legacy) policy

end LeanPrint.Compiler
