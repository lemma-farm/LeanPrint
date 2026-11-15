import LeanPrint.Compile

/-! Core-only inputs shared by compiler, native TeX and browser regressions. -/
open Lean Meta Elab Term LeanPrint LeanPrint.Compiler
namespace OpenPropositionFixture

print_html_macro "\\claimNumber" := "7"
print_preamble "\\providecommand{\\claimNumber}{7}"
@[tex_name "\\claimNumber"] def seven : Nat := 7
theorem named : seven = seven := rfl

def localDefinition : TermElabM DeclarationCompilation :=
  withLetDecl `chosen (mkConst ``Nat) (mkNatLit 7) fun chosen => do
    compileProposition (← mkEq chosen chosen) "local-definition"

def shadowed : TermElabM DeclarationCompilation :=
  withLocalDeclD `x (mkConst ``Nat) fun a =>
    withLocalDeclD `x (mkConst ``Nat) fun b => do
      compileProposition (← mkEq a b) "shadowed"

def macroClaim : TermElabM DeclarationCompilation := do
  compileProposition (← mkEq (mkConst ``seven) (mkConst ``seven)) "macro"

def ordinary : TermElabM DeclarationCompilation :=
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    compileProposition (← mkEq n n) "ordinary"

partial def localTargets : Core.MathFragment → Array String
  | .reference target children => target.bindingId.toArray ++ children.flatMap localTargets
  | .group children => children.flatMap localTargets
  | _ => #[]

end OpenPropositionFixture
