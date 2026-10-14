import LeanPrint.AnalysisExtras
import LeanPrint.Export
open Lean Meta Elab Command Term
elab "#renders " t:term " contains " needle:str : command => do
  let rendered ← liftTermElabM do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    LeanTeX.run_latexPP (← instantiateMVars e) { familySubscripts := false, allowShadowing := false }
  unless (rendered.splitOn needle.getString).length > 1 do
    throwError "Expected {needle.getString} in {rendered}"

elab "#renders " t:term " excludes " needle:str : command => do
  let rendered ← liftTermElabM do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    LeanTeX.run_latexPP (← instantiateMVars e) { familySubscripts := false, allowShadowing := false }
  if (rendered.splitOn needle.getString).length > 1 then
    throwError "Did not expect {needle.getString} in {rendered}"




-- Finiteness is evidence, not a naming convention or a cast-erasure policy.
#renders (fun (M : ENNReal) (_ : M < ⊤) => M.toReal) excludes "\\operatorname{toReal}"
#renders (fun (M N : ENNReal) (_ : M < ⊤) (_ : N < ⊤) => (M*N).toReal) excludes "\\operatorname{toReal}"
#renders (fun (M N : ENNReal) (_ : M ≠ ⊤) (_ : N ≠ ⊤) => (M+N).toReal) excludes "\\operatorname{toReal}"
#renders (fun (x : ℝ) (y : NNReal) => (ENNReal.ofReal x * (y : ENNReal)).toReal) excludes "\\operatorname{toReal}"
#renders (fun (M N : ENNReal) (_ : M < ⊤) (_ : N < ⊤) => let P := M*N; P.toReal) excludes "\\operatorname{toReal}"
#renders (fun (M : ENNReal) => M.toReal) contains "\\operatorname{toReal}"
#renders ((⊤ : ENNReal).toReal) contains "\\operatorname{toReal}"
#renders (fun (M N : ENNReal) (_ : M < ⊤) => (M*N).toReal) contains "\\operatorname{toReal}"
#renders (fun (M N : ENNReal) (_ : M < ⊤) => (M+N).toReal) contains "\\operatorname{toReal}"
#renders (fun (M N : ENNReal) (_ : M < ⊤) (_ : 0 < N) => (M/N).toReal) excludes "\\operatorname{toReal}"
#renders (fun (M N : ENNReal) (_ : M < ⊤) => (M/N).toReal) contains "\\operatorname{toReal}"

-- Actual document traversal must retain let values for proof-supported rendering.
def finiteProductStatement : Prop :=
  ∀ M N : ENNReal, M < ⊤ → N < ⊤ →
    let P := M * N
    P.toReal ≤ 1

elab "#check_finite_export" : command => do
  let j ← liftTermElabM <|
    ((LeanPrint.declaration ``finiteProductStatement).run
      {familySubscripts := false, allowShadowing := false}).run' {}
  let mut leaf := (j.getObjValAs? Lean.Json "definition").toOption.get!
  leaf := (leaf.getObjValAs? Lean.Json "body").toOption.get!
  while (leaf.getObjVal? "body").isOk do
    leaf := (leaf.getObjVal? "body").toOption.get!
  let tex := (leaf.getObjValAs? String "tex").toOption.get!
  if (tex.splitOn "\\operatorname{toReal}").length > 1 then
    throwError "Conversion remained in finite local let: {tex}"
#check_finite_export
