import LeanPrint.Mathematics

open Lean Meta Elab Command

#guard "Pηx".toLatex == "P\\eta{}x"
#guard "Hηx".toLatex == "H\\eta{}x"
#guard "αβ".toLatex == "\\alpha\\beta"
#guard "η_x".toLatex == "\\eta_{x}"
#guard MathPresentation.literalDeclarationName `Pηx == "\\mathrm{P\\eta{}x}"
#guard MathPresentation.literalDeclarationName `Hηx == "\\mathrm{H\\eta{}x}"
#guard MathPresentation.literalDeclarationName `Pη_x == "\\mathrm{P\\eta\\_x}"

run_cmd do
  let binder := MathPresentation.identifier `Pηx
  unless (binder.splitOn "\\eta{}x").length > 1 do
    throwError "Mixed variable identifier is unsafe: {binder}"
  let name ← liftCoreM <| withOptions (fun o => o.setBool `LeanPrint.previewStyle true) <|
    MathPresentation.declarationName `Hηx
  unless (name.splitOn "\\eta{}x").length > 1 do
    throwError "Mixed preview declaration name is unsafe: {name}"


-- Lean's quotation delimiters are parser syntax, not part of a mathematical
-- binder. An explicit underscore specifies the intended infinity index.
#guard MathPresentation.identifier (.mkSimple "c_∞") == "c_{\\infty}"
#guard MathPresentation.identifier (.mkSimple "X₊") == "X_{+}"
#guard MathPresentation.identifier (.mkSimple "X₋") == "X_{-}"
#guard (Lean.Name.mkSimple "X₊").toLatex == "X_{+}"


run_cmd do
  for (char, exponent) in [('⁰', "0"), ('ᵏ', "k"), ('ʲ', "j")] do
    let some glyph ← Lean.Elab.Command.liftCoreM <| LeanPrint.lookup (`glyph ++ Lean.Name.mkSimple (String.singleton char))
      | throwError "Missing superscript text glyph {char}"
    unless glyph.tex == "\\ensuremath{{}^{" ++ exponent ++ "}}" do
      throwError "Incorrect superscript text glyph: {glyph.tex}"
