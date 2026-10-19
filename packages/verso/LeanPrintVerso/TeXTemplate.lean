import Verso.Output.TeX

namespace LeanPrintVerso.TeXTemplate
open Verso.Output

/-- Interpolate the variable-only subset of Jinja into native Verso TeX.
Values are already escaped text or trusted TeX; they are never parsed again.
Control flow and expressions belong to the Lean host, not the template. -/
def render (template : String) (values : Array (String × TeX)) : Except String TeX := do
  if (template.splitOn "{%").length > 1 || (template.splitOn "{#").length > 1 then
    throw "TeX templates support only {{ variable }} slots, not Jinja blocks or comments"
  let parts := template.splitOn "{{"
  let mut output : Array TeX := #[.raw (parts.headD "")]
  for part in parts.drop 1 do
    let pieces := part.splitOn "}}"
    unless pieces.length > 1 do
      throw "Unclosed {{ variable }} slot in TeX template"
    let name := (pieces.headD "").trimAscii.toString
    unless name.toList.head?.any (fun c => c.isAlpha || c == '_') &&
        name.toList.all (fun c => c.isAlphanum || c == '_') do
      throw s!"Expected a variable name in TeX template, got '{name}'"
    if ["true", "false", "none", "True", "False", "None"].contains name then
      throw s!"Jinja literal '{name}' is not a template variable"
    let some (_, value) := values.find? (·.1 == name)
      | throw s!"Unknown TeX template variable '{name}'"
    output := output.push value |>.push (.raw (String.intercalate "}}" (pieces.drop 1)))
  return .seq output

end LeanPrintVerso.TeXTemplate
