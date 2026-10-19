import LeanPrint.Core.Decode
import LeanPrint.Core.Presentation

open Lean

/-- Exercise the production projection against independently captured plans. -/
unsafe def main (paths : List String) : IO Unit := do
  for path in paths do
    let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
    let plan ← IO.ofExcept (fromJson? json : Except String LeanPrint.Core.PlannedDocument)
    let packet ← IO.ofExcept plan.presentationJson
    IO.println packet.compress
