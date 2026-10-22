import LeanPrint.Presentation
import LeanPrint.Compiler

/-! Mathematical display keeps exact expressions and unsupported fragments as
inspectable evidence while preserving the supported parts of an inequality. -/
open Lean Meta Elab Command Term LeanPrint

namespace TheoremPresentation
opaque unknownSize : Nat → Nat

theorem partialEstimate (n : Nat) : unknownSize n ≤ unknownSize n + 1 := Nat.le_succ _

private partial def finalFormula : Core.Logical → Core.Formula
  | .formula f => f
  | .scope _ _ body | .assumption _ _ _ body | .letBindings _ body => finalFormula body
  | .group _ _ _ => default

private partial def hasFallback : Core.MathFragment → Bool
  | .fallback .. => true
  | .text _ => false
  | .reference _ xs | .group xs => xs.any hasFallback

run_elab do
  let result ← Compiler.compileDeclaration {name := ``partialEstimate, occurrenceId := "partial"}
  let f := finalFormula result.declaration.original.body
  unless f.leanFallback.isNone && f.fragments.any hasFallback && f.tex.contains "\\leq" do
    throwError "A single unsupported symbol discarded the supported inequality: {f.tex}"

elab "#scalar_display " t:term " equals " expected:str : command => do
  let value ← liftTermElabM do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    let p ← LeanTeX.runLatexPP (← instantiateMVars e) {}
    pure p.render.1.plain
  unless value == expected.getString do throwError "Expected {expected.getString}, got {value}"

set_option LeanPrint.showScalarTypes false in
#scalar_display ((0 : ℝ)) equals "0"

set_option LeanPrint.showScalarTypes false in
#scalar_display ((3 : ℤ)) equals "3"

-- Non-scalar type information is retained under the scalar-only policy.
set_option LeanPrint.showScalarTypes false in
#scalar_display ((0 : Fin 5)) equals r"{0}_{(\{0,\ldots,4\})}"

end TheoremPresentation
