import Verso.Output.TeX

/-! Small, explicit prose conventions shared by native TeX consumers.

This is the existing authoring contract (text, backticked code, dollar-delimited
math), not a Markdown interpreter. Tokenization precedes whitespace cleanup so
TeX comments and line breaks inside explicitly authored math remain literal.
Mathematical formulas and source excerpts do not pass through this module's
prose normalization. -/
namespace LeanPrintVerso.Prose
open Lean Verso.Output

inductive Segment where
  | text (value : String)
  | code (value : String)
  | math (value : String) (display : Bool)
  deriving BEq, Repr

def escapeChar (glyphs : Json) (char : Char) : String :=
  let value := String.singleton char
  if let .ok replacement := glyphs.getObjValAs? String value then replacement else
  match char with
  | '\\' => "\\textbackslash{}"
  | '&' => "\\&"
  | '<' => "\\textless{}"
  | '>' => "\\textgreater{}"
  | '%' => "\\%"
  | '$' => "\\$"
  | '#' => "\\#"
  | '_' => "\\_"
  | '{' => "\\{"
  | '}' => "\\}"
  | '~' => "\\textasciitilde{}"
  | '^' => "\\textasciicircum{}"
  | _ => value

/-- Literal escaping, with no whitespace or identifier rewriting. -/
def text (glyphs : Json) (value : String) : TeX :=
  .raw <| String.join (value.toList.map (escapeChar glyphs))

/-- Project literal glyphs inside math without rewriting TeX control words.
The same asset is used by checked formulas and explicitly authored prose math. -/
def mathGlyphs (glyphs : Json) (tex : String) : String := Id.run do
  let chars := tex.toList.toArray
  let mut pieces : Array String := #[]
  let mut i := 0
  while i < chars.size do
    let char := chars[i]!
    if char == '\\' then
      pieces := pieces.push (String.singleton char)
      i := i + 1
      if i < chars.size then
        let next := chars[i]!
        if next.isAlpha && next.toNat < 128 then
          while i < chars.size && chars[i]!.isAlpha && chars[i]!.toNat < 128 do
            pieces := pieces.push (String.singleton chars[i]!)
            i := i + 1
        else
          pieces := pieces.push (String.singleton next)
          i := i + 1
    else
      let key := String.singleton char
      pieces := pieces.push ((glyphs.getObjValAs? String key).toOption.getD key)
      i := i + 1
  return String.join pieces.toList

/-- Identifier breakpoints never alter spelling or split a TeX escape. No
glyph substitutions apply to literal code or Lean identifiers. -/
def identifier (value : String) : TeX := .raw <| Id.run do
  let mut result := ""
  for char in value.toList do
    result := result ++ escapeChar (Json.mkObj []) char
    if char == '.' || char == '_' then result := result ++ "\\allowbreak{}"
  return result

private def normalizeWhitespace (value : String) (paragraphs : Bool) : String := Id.run do
  let mut result := ""
  let mut pending := false
  let mut newlines := 0
  for char in value.toList do
    if char.isWhitespace then
      pending := true
      if char == '\n' then newlines := newlines + 1
    else
      if pending then result := result ++ (if paragraphs && newlines > 1 then "\n\n" else " ")
      result := result.push char
      pending := false
      newlines := 0
  if pending then result := result ++ (if paragraphs && newlines > 1 then "\n\n" else " ")
  return result

def code (value : String) : TeX :=
  .command "texttt" #[] #[identifier (normalizeWhitespace value false |>.trimAscii.toString)]

private partial def takeDelimited (closing : List Char) (chars : List Char)
    (acc : List Char := []) : Option (String × List Char) :=
  if closing.isPrefixOf chars then
    some (String.ofList acc.reverse, chars.drop closing.length)
  else
    match chars with
    | [] => none
    | '\\' :: next :: rest => takeDelimited closing rest (next :: '\\' :: acc)
    | char :: rest => takeDelimited closing rest (char :: acc)

private partial def takeSingleMath (chars : List Char)
    (acc : List Char := []) : Option (String × List Char) :=
  match chars with
  | '$' :: '$' :: _ => none
  | '$' :: rest => some (String.ofList acc.reverse, rest)
  | '\\' :: next :: rest => takeSingleMath rest (next :: '\\' :: acc)
  | char :: rest => takeSingleMath rest (char :: acc)
  | [] => none

/-- Parse only explicitly delimited spans. Unmatched delimiters remain text. -/
partial def parse (value : String) : Array Segment :=
  go value.trimAscii.toString.toList [] #[]
where
  flush (plain : List Char) (output : Array Segment) : Array Segment :=
    if plain.isEmpty then output else
      output.push (.text (normalizeWhitespace (String.ofList plain.reverse) true))
  go (chars : List Char) (plain : List Char) (output : Array Segment) : Array Segment :=
    match chars with
    | [] => flush plain output
    | '\\' :: '$' :: rest => go rest ('$' :: '\\' :: plain) output
    | '`' :: rest =>
      match takeDelimited ['`'] rest with
      | some (body, tail) => go tail [] ((flush plain output).push (.code body))
      | none => go rest ('`' :: plain) output
    | '$' :: '$' :: rest =>
      match takeDelimited ['$', '$'] rest with
      | some (body, tail) => go tail [] ((flush plain output).push (.math body true))
      | none => go rest ('$' :: '$' :: plain) output
    | '$' :: rest =>
      match takeSingleMath rest with
      | some (body, tail) => go tail [] ((flush plain output).push (.math body false))
      | none => go rest ('$' :: plain) output
    | char :: rest => go rest (char :: plain) output

def render (glyphs : Json) (value : String) : TeX := .seq <| (parse value).map fun
  | .text value => text glyphs value
  | .code value => code value
  | .math value display =>
    let delimiter := if display then "$$" else "$"
    .raw (delimiter ++ mathGlyphs glyphs value ++ delimiter)

end LeanPrintVerso.Prose
