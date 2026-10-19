import LeanPrintVerso.Examples.Article

/-! A small JSON specification for the article example. Shared editorial
policy is applied while planning source documents. Physical settings can be
applied to an existing plan without changing its content selection. -/
namespace LeanPrintVerso.Examples
open Lean LeanPrint.Core

structure BodyStyle where
  compactRows : Bool := true
  wrapRows : Bool := false
  deriving ToJson, FromJson

structure Specification where
  presentation : Option Policy := none
  body : BodyStyle := {}
  article : Article.Style := {}

/-- Merge a partial specification with typed defaults and reject misspelled
settings. This is configuration parsing, never a rewrite of a saved plan. -/
private def configured {α : Type} [ToJson α] [FromJson α]
    (defaults : α) (json : Json) : Except String α := do
  let .obj supplied := json | throw "Expected an object of settings"
  let mut merged := toJson defaults
  for (key, value) in supplied.toList do
    unless (merged.getObjVal? key).isOk do throw s!"Unknown setting: {key}"
    merged := merged.setObjVal! key value
  fromJson? merged

def Specification.fromJson (json : Json) : Except String Specification := do
  let .obj fields := json | throw "Expected an article specification object"
  for (key, _) in fields.toList do
    unless ["presentation", "body", "article"].contains key do
      throw s!"Unknown specification section: {key}"
  let presentation ← match json.getObjVal? "presentation" with
    | .ok value => some <$> Policy.fromPartialJson value
    | .error _ => pure none
  let body ← match json.getObjVal? "body" with
    | .ok value => configured ({} : BodyStyle) value
    | .error _ => pure {}
  let article ← match json.getObjVal? "article" with
    | .ok value => configured ({} : Article.Style) value
    | .error _ => pure {}
  unless [10, 11, 12].contains article.bodySize do
    throw "Article bodySize must be 10, 11 or 12 points"
  return {presentation, body, article}

def Specification.bodyOptions (spec : Specification) : TeXBody.Options :=
  {compactRows := spec.body.compactRows, wrapRows := spec.body.wrapRows}

end LeanPrintVerso.Examples
