import LeanPrint.Bridge.Legacy
import LeanPrint.Core.Plan
import LeanPrint.Core.Validate

/-! Convert either exact legacy JSON format to one checked schema-3 plan.
Usage: `lean --run scripts/Convert.lean INPUT OUTPUT [POLICY.json]`. -/
open Lean

def convert (input output : String) (policy : LeanPrint.Core.Policy := {}) : IO UInt32 := do
  let contents ← IO.FS.readFile input
  match Json.parse contents with
  | .error message =>
    IO.eprintln s!"{input}: invalid JSON: {message}"
    return 1
  | .ok legacy =>
    match LeanPrint.Bridge.Legacy.anyDocument legacy with
    | .error message =>
      IO.eprintln s!"{input}: {message}"
      return 1
    | .ok document =>
      match LeanPrint.Core.validate document with
      | .error message =>
        IO.eprintln s!"{input}: invalid typed presentation: {message}"
        return 1
      | .ok () =>
        let plan := LeanPrint.Core.plan document policy
        match LeanPrint.Core.validatePlannedDocument plan with
        | .error message =>
          IO.eprintln s!"{input}: invalid planned document: {message}"
          return 1
        | .ok () =>
          unless plan.coverage.accountingComplete do
            IO.eprintln s!"{input}: selection coverage is incomplete"
            return 1
          IO.FS.writeFile output (plan.toJson.compress ++ "\n")
          return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | [input, output] => convert input output
  | [input, output, policyPath] =>
    let contents ← IO.FS.readFile policyPath
    match Json.parse contents >>= LeanPrint.Core.Policy.fromPartialJson with
    | .ok policy => convert input output policy
    | .error message =>
      IO.eprintln s!"{policyPath}: invalid presentation policy: {message}"
      return 1
  | _ =>
    IO.eprintln "usage: Convert INPUT.json OUTPUT.json [POLICY.json]"
    return 2
