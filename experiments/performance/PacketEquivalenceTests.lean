import experiments.performance.PacketEquivalence

open Lean LeanPrint.Performance

private def obj := Json.mkObj
private def text := Json.str

private def target (id encoded : String) (occurrence : Nat := 0) : Json :=
  obj [("id", text encoded), ("bindingId", text id), ("occurrence", toJson occurrence)]

private def fixture (first second encoded : String) : Json :=
  obj [("bindings", toJson #[
      obj [("kind", text "variable"), ("id", text first), ("name", text "x")],
      obj [("kind", text "hypothesis"), ("id", text second), ("name", text "h")]]),
    ("references", toJson #[first, second, first]),
    ("fragment", obj [("kind", text "reference"), ("target", target first encoded)]),
    ("tex", text "x + _uniq.10"),
    ("sourceSpan", obj [("text", text "_uniq.10"), ("id", text "_uniq.10")]),
    ("declaration", obj [("kind", text "definition"), ("id", text "_uniq.10")]),
    ("metadata", obj [("id", text "_uniq.10")])]

private def expect (label : String) (equal : Bool) (left right : Json) : IO Unit := do
  match comparePackets left right with
  | .ok () => unless equal do throw <| IO.userError s!"{label}: unequal packets accepted"
  | .error error => if equal then throw <| IO.userError s!"{label}: {error}"

def main : IO Unit := do
  let left := fixture "_uniq.10" "_uniq.20" "2_1_0_5_95_117_110_105_113_10"
  let right := fixture "_uniq.110" "_uniq.220" "2_1_0_5_95_117_110_105_113_110"
  expect "exact comparison" true left left
  expect "bijection in typed slots" true left right
  expect "reverse bijection" true right left
  expect "literal TeX" false left (right.setObjVal! "tex" (text "x + _uniq.110"))
  expect "literal source" false left (right.setObjVal! "sourceSpan"
    (obj [("text", text "_uniq.110"), ("id", text "_uniq.10")]))
  expect "source id is literal" false left (right.setObjVal! "sourceSpan"
    (obj [("text", text "_uniq.10"), ("id", text "_uniq.110")]))
  expect "declaration id is literal" false left (right.setObjVal! "declaration"
    (obj [("kind", text "definition"), ("id", text "_uniq.110")]))
  expect "unknown metadata id is literal" false left (right.setObjVal! "metadata"
    (obj [("id", text "_uniq.110")]))
  expect "identity substitution" false left
    (right.setObjVal! "references" (toJson #["_uniq.220", "_uniq.110", "_uniq.220"]))
  expect "merged identities" false left
    (fixture "_uniq.110" "_uniq.110" "2_1_0_5_95_117_110_105_113_110")
  expect "split identity" false left
    (right.setObjVal! "references" (toJson #["_uniq.110", "_uniq.220", "_uniq.111"]))
  expect "encoded and plain identity disagree" false left
    (fixture "_uniq.110" "_uniq.220" "2_1_0_5_95_117_110_105_113_111")
  expect "identity encoding changed" false left (fixture "_uniq.110" "_uniq.220" "_uniq.110")
  expect "literal replaces identity" false left
    (right.setObjVal! "references" (toJson #["x", "_uniq.220", "_uniq.110"]))
  expect "occurrence numbers remain exact" false left (right.setObjVal! "fragment"
    (obj [("kind", text "reference"),
      ("target", target "_uniq.110" "2_1_0_5_95_117_110_105_113_110" 1)]))
  expect "dropped scope binding" false left (right.setObjVal! "bindings" (toJson (#[] : Array Json)))
  expect "arbitrary field names are not identities" false
    (obj [("caption", text "_uniq.10")]) (obj [("caption", text "_uniq.110")])
  expect "noncanonical names are literal" false
    (obj [("binderId", text "_uniq.010")]) (obj [("binderId", text "_uniq.110")])
  IO.println "Packet equivalence: 18 independent positive and negative controls passed"
