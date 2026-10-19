import LeanPrint.Compiler
import LeanTeX.Builtins

open Lean LeanPrint

namespace DefinitionTypePresentation

def Functions := Nat → Nat
set_option linter.defProp false in
def UniversalPredicate : Prop := ∀ n : Nat, n = n

@[print_definition_presentation] def describeFunctionType : DefinitionPresentationCallback := fun e => do
  if e.isForall then return some (LeanPrint.atom "FUNCTION_SPACE")
  return none

set_option LeanPrint.compact true

elab "#check_definition_type_presentation" : command => do
  let compiled ← Elab.Command.liftTermElabM <| Compiler.compileDeclarations #[
    { name := ``Functions, occurrenceId := "functions" },
    { name := ``UniversalPredicate, occurrenceId := "predicate" }]
  let some functions := compiled.declaration? "functions" | throwError "Missing type alias"
  let .formula formula := functions.displayBody | throwError "Function type became a logical scope"
  unless formula.tex.contains "FUNCTION_SPACE" do throwError "Lost complete root presentation"
  let some definition := functions.original.definition | throwError "Missing definition evidence"
  let .formula rhs := definition.body | throwError "Type alias was not represented as a formula"
  let _ := rhs
  let some evidence := functions.original.evidence | throwError "Lost structural type evidence"
  unless (evidence.getObjVal? "definition" >>= fun j => j.getObjVal? "body" >>=
      fun j => j.getObjVal? "structuralEvidence" >>= fun j => j.getObjValAs? String "kind").toOption == some "forall" do
    throwError "Lost original function-type binder tree"
  let some predicate := compiled.declaration? "predicate" | throwError "Missing predicate"
  match predicate.displayBody with
  | .scope .. => pure ()
  | _ => throwError "A proposition's universal quantifier was collapsed"

#check_definition_type_presentation
end DefinitionTypePresentation
