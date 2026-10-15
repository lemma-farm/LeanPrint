import LeanPrint.Bridge.LegacyDocument

open Lean

private def leaf (tex : String) : Json := Json.mkObj [("kind", toJson "const"), ("tex", toJson tex)]
private def argument (value : Json) : Json := Json.mkObj [("explicit", toJson true), ("expr", value)]
private def conditions : Json := Json.mkObj [
  ("kind", toJson "app"), ("layout", toJson "sequence"),
  ("label", toJson "The following hold"),
  ("args", toJson #[argument (leaf "P(x,y)"), argument (leaf "Q(x,y)")])]
private def witness : Json := Json.mkObj [
  ("kind", toJson "app"), ("layout", toJson "binder"), ("label", toJson "There exists"),
  ("args", toJson #[argument (Json.mkObj [
    ("kind", toJson "lambda"), ("id", toJson "y"), ("name", toJson "y"),
    ("bindingTex", toJson "y ∈ Y"), ("type", leaf "Y"), ("body", conditions)])])]
private def setScope : Json := Json.mkObj [
  ("kind", toJson "scope"), ("label", toJson "Consists of"),
  ("id", toJson "x"), ("bindingTex", toJson "x ∈ X"), ("body", witness)]
private def migrated := LeanPrint.Document.logicalTree setScope
private def existential := (migrated.getObjVal? "body").toOption.get!
#guard (existential.getObjValAs? String "continuation").toOption == some "such that the following hold"
private def group := (existential.getObjVal? "body").toOption.get!
#guard (group.getObjValAs? String "label").toOption == some ""
#guard ((group.getObjValAs? (Array Json) "children").toOption.get!).size == 2
-- A standalone group still owns its authored heading.
#guard ((LeanPrint.Document.logicalTree conditions).getObjValAs? String "label").toOption ==
  some "The following hold"
