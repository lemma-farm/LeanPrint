import LeanPrint.Bridge.Legacy
import LeanPrint.Bridge.LegacyDocument
import LeanPrint.Core.Plan

open Lean

private def leaf (tex : String) : Json := Json.mkObj [("kind", toJson "const"), ("tex", toJson tex)]
private def argument (value : Json) : Json := Json.mkObj [("explicit", toJson true), ("expr", value)]
private def conditions : Json := Json.mkObj [
  ("kind", toJson "app"), ("layout", toJson "sequence"),
  ("label", toJson "The following hold"),
  ("args", toJson #[argument (leaf "P(x,y)"), argument (leaf "Q(x,y)")])]
private def witness : Json := Json.mkObj [
  ("kind", toJson "app"), ("layout", toJson "binder"), ("label", toJson "There exists"),
  ("fn", Json.mkObj [("name", toJson "Exists")]),
  ("args", toJson #[argument (Json.mkObj [
    ("kind", toJson "lambda"), ("id", toJson "y"), ("name", toJson "y"),
    ("bindingTex", toJson "y ∈ Y"), ("type", leaf "Y"),
    ("isProp", toJson false), ("instance", toJson false), ("body", conditions)])])]
private def setScope : Json := Json.mkObj [
  ("kind", toJson "scope"), ("label", toJson "Consists of"),
  ("id", toJson "x"), ("bindingTex", toJson "x ∈ X"),
  ("bindingFragments", toJson (#[] : Array Json)), ("body", witness)]
private def migrated := LeanPrint.Document.logicalTree setScope
private def existential := (migrated.getObjVal? "body").toOption.get!
#guard (existential.getObjValAs? String "scopeKind").toOption == some "existential"
#guard (existential.getObjVal? "continuation").toOption.isNone
private def group := (existential.getObjVal? "body").toOption.get!
#guard (group.getObjValAs? String "label").toOption == some "The following hold"
#guard ((group.getObjValAs? (Array Json) "children").toOption.get!).size == 2
-- A standalone group still owns its authored heading.
#guard ((LeanPrint.Document.logicalTree conditions).getObjValAs? String "label").toOption ==
  some "The following hold"

-- The bridge retains the authored heading; shared planning moves it to the
-- existential continuation exactly once, without changing either operand.
private def rawDocument : Json := Json.mkObj [
  ("schema", toJson (2 : Nat)), ("mode", toJson "pretty"),
  ("title", toJson "Imported group heading"), ("preamble", toJson ""),
  ("glyphs", Json.mkObj []), ("declarations", toJson #[Json.mkObj [
    ("name", toJson "ImportedGroupHeading.example"), ("title", toJson "Example"),
    ("kind", toJson "theorem"), ("section", toJson ""), ("doc", toJson ""),
    ("leanType", toJson ""), ("hasSorry", toJson false), ("newPage", toJson false),
    ("htmlMacros", Json.mkObj []),
    ("type", Json.mkObj [("tex", toJson ""), ("logical", migrated)])]])]

private def plannedBody : Option LeanPrint.Core.PlannedLogical := do
  let document ← (LeanPrint.Bridge.Legacy.document rawDocument).toOption
  let planned := LeanPrint.Core.plan document
  let declaration ← (planned.blocks.flatMap LeanPrint.Core.PlannedBlock.declarations)[0]?
  return declaration.displayBody

#guard match plannedBody with
  | some (.scope "Consists of" false _ ""
      (.scope "There exists" false _ "such that the following hold"
        (.group .sequence "" #[.formula first, .formula second]) _ _) _ _) =>
    first.tex == "P(x,y)" && second.tex == "Q(x,y)"
  | _ => false
