import LeanPrintVerso.Examples.Article

open Verso.Output LeanPrintVerso

def main : IO Unit := do
  let values : Array (String × TeX) := #[
    ("title", .text "A_B"),
    ("body", .raw "{{ title }}{% keep %}{# keep #}\\alpha_{i}"),
    ("empty", .empty)]
  let result ← IO.ofExcept <| TeXTemplate.render
    "prefix {{ title }} / {{body}} / {{ empty }} / {{title}} suffix" values
  unless result.asString == "prefix A\\_B / {{ title }}{% keep %}{# keep #}\\alpha_{i} /  / A\\_B suffix" do
    throw <| IO.userError "Template interpolation escaped raw TeX or reinterpreted an inserted value"
  for template in ["{{ missing }}", "{{title", "{{ title|safe }}", "{{ 1title }}",
                   "{% if title %}x{% endif %}", "{# comment #}", "{{ true }}", "{{ }}"] do
    match TeXTemplate.render template values with
    | .error _ => pure ()
    | .ok _ => throw <| IO.userError s!"Invalid template accepted: {template}"
  let keys := #["body_size", "main_font", "sans_font", "mono_font", "presentation_packages",
    "component_style", "article_style", "running_headings", "registrations", "title", "body"]
  let slots := keys.map fun key => (key, TeX.raw (s!"[{key}]" ++ "{{untouched}}"))
  let output ← IO.ofExcept <| TeXTemplate.render Examples.Article.defaultTemplate slots
  IO.println <| Lean.Json.compress <| Lean.Json.mkObj [
    ("template", Lean.toJson Examples.Article.defaultTemplate),
    ("values", Lean.Json.mkObj <| slots.toList.map fun (key, value) => (key, Lean.toJson value.asString)),
    ("output", Lean.toJson output.asString)]
