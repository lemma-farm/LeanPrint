import LeanPrint.Core.Model

/-! Extract the printer's existing `\htmlData{lean-ref=...}{...}` ownership
markers into structured mathematical fragments. This parses only that exact
printer-owned wrapper; it does not infer identities from TeX or expressions. -/
namespace LeanPrint.Bridge.Navigation
open Lean LeanPrint.Core

private def marker : List Char := "\\htmlData{lean-ref=".toList

private def flush (nodes : Array MathFragment) (plain : String) : Array MathFragment :=
  if plain.isEmpty then nodes else nodes.push (.text plain)

private def validId (id : String) : Bool :=
  !id.isEmpty && id.toList.all (fun c => c.isDigit || c == '_')

/-- Parse one balanced wrapper body, preserving arbitrary TeX text and nested
reference ownership. Ordinary escaped braces do not affect brace depth. -/
private partial def scan (input : List Char) (inside : Bool) (depth : Nat := 0)
    (nodes : Array MathFragment := #[]) (plain : String := "") :
    Except String (Array MathFragment × List Char) := do
  match input with
  | [] =>
    if inside then throw "Unclosed LeanTeX navigation wrapper"
    return (flush nodes plain, [])
  | '\\' :: '{' :: rest =>
    scan rest inside depth nodes ((plain.push '\\').push '{')
  | '\\' :: '}' :: rest =>
    scan rest inside depth nodes ((plain.push '\\').push '}')
  | '{' :: rest =>
    scan rest inside (depth + 1) nodes (plain.push '{')
  | '}' :: rest =>
    if inside && depth == 0 then return (flush nodes plain, rest)
    scan rest inside (depth - 1) nodes (plain.push '}')
  | chars =>
    if marker.isPrefixOf chars then
      let afterPrefix := chars.drop marker.length
      let (idChars, afterId) := afterPrefix.span (· != '}')
      let id := String.ofList idChars
      unless validId id do throw s!"Invalid LeanTeX navigation ID `{id}`"
      match afterId with
      | '}' :: '{' :: body =>
        let (children, rest) ← scan body true
        let node := MathFragment.reference { id } children
        scan rest inside depth ((flush nodes plain).push node) ""
      | _ => throw "Malformed LeanTeX navigation wrapper"
    else
      match chars with
      | c :: rest => scan rest inside depth nodes (plain.push c)
      | [] => unreachable!

/-- Return marker-free TeX and exact nested printer-owned references. An empty
fragment array means the printer supplied no navigation markers. -/
def extract (tex : String) : Except String (String × Array MathFragment) := do
  if (tex.splitOn "\\htmlData{lean-ref=").length == 1 then return (tex, #[])
  let (fragments, rest) ← scan tex.toList false
  unless rest.isEmpty do throw "Unexpected text after navigation parse"
  let plain := String.join (fragments.toList.map MathFragment.plainTex)
  return (plain, fragments)

end LeanPrint.Bridge.Navigation
