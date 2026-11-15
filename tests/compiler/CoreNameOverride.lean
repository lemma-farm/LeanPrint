import tests.profiles.CoreNameOverride
import LeanPrint.Compiler

open Lean Meta Elab Term LeanPrint
run_elab do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
    let result ← Compiler.compileProposition (← mkEq x x) "profile"
    let .formula body := result.declaration.original.body | throwError "Expected equation"
    unless body.tex == "\\mathit{profile} = \\mathit{profile}" do
      throwError "Compiler import overrode the profile's naming rule"
