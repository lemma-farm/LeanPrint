import AnalysisDefsTargets.CKN
import LeanPrint.Compiler
import LeanPrint.Core.Decode

/-! Real consumer regression, retaining the frozen CKN declaration and its
authored source verbatim. No change to its mathematical definitions is needed. -/
open Lean LeanPrint LeanPrint.Compiler

attribute [local tex_name "\\mathsf{Data}"] AnalysisDefs.Fluids.NavierStokes.NSEData
attribute [local tex_name "D_xu"] AnalysisDefs.Fluids.NavierStokes.NSEData.Dxu

run_elab do
  let env ← getEnv
  let some source := (authoredSpans.getState env).find? fun entry =>
      entry.kind == "instance" && entry.source.contains "⟨SuitableWeakSolution.toNSEData⟩"
    | throwError "Missing real CKN coercion source"
  let result ← compileSourceEntry source "ckn/underlying-data"
  let some relationship := result.declaration.original.relationship
    | throwError "The real CKN instance did not produce a typed relationship"
  unless relationship.owner == "Targets.CKN.SuitableWeakSolution" &&
      relationship.projection == "Targets.CKN.SuitableWeakSolution.toNSEData" do
    throwError "Wrong real CKN relationship"
  unless result.declaration.original.source.any (·.text == source.source) &&
      result.declaration.context.size >= 5 do
    throwError "The CKN source or parameters were lost"
  let .formula f := result.declaration.displayBody | throwError "Missing real CKN map"
  if f.tex.contains "LeanCode" || f.tex.contains "CoeOut" then
    throwError "The real CKN relationship fell back to Lean: {f.tex}"
  unless (← ofExcept <| Core.decodePlan result.toJson).toJson == result.toJson do
    throwError "Real CKN plan did not round-trip"
  IO.FS.createDirAll "output/projection-coercion"
  IO.FS.writeFile "output/projection-coercion/ckn.json" result.toJson.pretty
  let object ← compileDeclarations #[
    {name := ``Targets.CKN.SuitableWeakSolution, occurrenceId := "ckn/suitable-solution",
      title := some "Suitable weak solutions"},
    {name := source.declarationName, occurrenceId := "ckn/underlying-data"}]
    (policy := {fieldDescriptions := .preferDescription})
  let #[.attachedDeclarations owner attachments] := object.planned.blocks
    | throwError "The real structure and its coercion were not composed together"
  unless owner.original.id == relationship.owner && attachments.size == 1 &&
      object.declarations.size == 2 &&
      object.planned.coverage.accountingComplete do
    throwError "The composed object lost a source occurrence"
  unless (← ofExcept <| Core.decodePlan object.toJson).toJson == object.toJson do
    throwError "Composed CKN object did not round-trip"
  IO.FS.writeFile "output/projection-coercion/ckn-object.json" object.toJson.pretty
