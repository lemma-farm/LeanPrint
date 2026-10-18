import LeanPrint.Core.Plan

/-! Independent synthetic cases migrated from the frozen Python document tests.
These exercise the new typed planner without loading the old Python renderer. -/

open Lean LeanPrint.Core

private def shown (tex : String) : Formula := { tex }

private def mkVariable (id name tex : String) : Binding :=
  { id, name, display := shown tex, type := shown "Type" }

private def hypothesis (id tex : String) : Binding :=
  { id, name := id, display := shown tex, type := shown tex, kind := .hypothesis }

private def probes : Array (String × Logical) := #[
  ("singleConjunct", .group .sequence "All hold" #[.formula (shown "a \\le b \\le c")]),
  ("boundedAssumption", .scope {kind := .universal} #[mkVariable "p" "P" "P : N"]
    (.scope {kind := .assumption, label := "If"} #[hypothesis "bound" "\\forall n\\in\\mathbb N;\\;x\\in\\Omega,\\;0\\leq P(n,x)\\leq1"]
      (.scope {kind := .universal} #[mkVariable "l" "L" "L : E"]
        (.formula (shown "Q(L)"))))),
  ("predicateScope", .scope {kind := .custom, label := "For almost every"}
    #[mkVariable "x" "x" "x \\in X\\text{ with respect to }\\mu"]
    (.group .sequence "All hold" #[.formula (shown "P(x)"),
      .scope {kind := .universal} #[mkVariable "y" "y" "y \\in Y"]
        (.formula (shown "Q(x,y)"))])),
  ("suppliedSequence", .group .sequence "All hold" #[
    .formula { tex := "a \\leq b \\leq c", provenance := .derived "inequality-chain" #["left", "right"] },
    .formula (shown "P")])
]

private def lowerField : Field :=
  { id := "Parcel.lower", name := "lower", isProp := true,
    binding := shown "lower", type := .formula (shown "L") }

private def upperField : Field :=
  { id := "Parcel.upper", name := "upper", isProp := true,
    binding := shown "upper", type := .formula (shown "U") }

private def groupedField : Field :=
  { id := "Parcel.lower+upper", name := "lower, upper", isProp := true,
    binding := shown "lower, upper", type := .formula (shown "0 \\leq P \\leq 1"),
    sources := #["Parcel.lower", "Parcel.upper"] }

private def groupedFields : PlannedDeclaration :=
  planDeclaration {
    id := "Parcel", title := "Parcel", kind := .structure,
    body := .formula (shown "Parcel"), fields := #[lowerField, upperField],
    fieldPresentation := #[groupedField]
  }

private def parentBundle : Parent :=
  { name := "Base", type := shown "B", components := some (shown "w"),
    fields := #[lowerField, upperField] }

private def inheritedField : Field :=
  { id := "ExtendedParcel.toBase", name := "toBase",
    binding := shown "toBase", type := .formula (shown "B"), parent := true }

private def inheritedFields (policy : Policy) : PlannedDeclaration :=
  planDeclaration {
    id := "ExtendedParcel", title := "Extended parcel", kind := .structure,
    body := .formula (shown "ExtendedParcel"),
    parents := #[parentBundle], fields := #[inheritedField]
  } policy

def main (args : List String) : IO UInt32 := do
  let some target := args.head? | IO.eprintln "Expected output path"; return 2
  let data := Json.mkObj ((probes.toList.map fun (name, source) =>
    (name, (planLogical source).toJson)) ++
    [("groupedFields", groupedFields.toJson),
     ("inheritedFields", (inheritedFields {}).toJson),
     ("inheritedFieldsExpanded", (inheritedFields {expandInheritedFields := true}).toJson)])
  IO.FS.writeFile target (data.pretty ++ "\n")
  return 0
