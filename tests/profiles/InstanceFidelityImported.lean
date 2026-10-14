import tests.profiles.InstanceFidelityCustom

open Lean Elab Command Term LeanTeX

private def renderTerm (stx : Syntax) : CommandElabM String := liftTermElabM do
  let e ← elabTerm stx none
  synthesizeSyntheticMVarsNoPostponing
  return (← runLatexPP (← instantiateMVars e) {}).latex.1

private def contains (s part : String) : Bool := (s.splitOn part).length > 1
private def count (s part : String) : Nat := (s.splitOn part).length - 1

run_cmd do
  let norm ← renderTerm (← `(term| ‖(2 : FidelityImported.RealCarrier)‖))
  let normPrefix ← renderTerm
    (← `(term| @Norm.norm FidelityImported.RealCarrier FidelityImported.importedNorm))
  unless contains norm "\\operatorname{norm}" && contains norm "importedNorm" &&
      count norm "\\LeanCode{" == 1 &&
      contains normPrefix "\\operatorname{norm}" && contains normPrefix "importedNorm" &&
      count normPrefix "\\LeanCode{" == 1 do
    throwError "imported global Real norm silently used canonical bars: {norm} / {normPrefix}"
  let inner ← renderTerm (← `(term| inner ℝ (2 : ℝ) (3 : ℝ)))
  let innerPrefix ← renderTerm
    (← `(term| @Inner.inner ℝ ℝ FidelityImported.importedInner (2 : ℝ)))
  unless contains inner "\\operatorname{inner}" && contains inner "importedInner" &&
      count inner "\\LeanCode{" == 1 &&
      contains innerPrefix "\\operatorname{inner}" && contains innerPrefix "importedInner" &&
      count innerPrefix "\\LeanCode{" == 1 do
    throwError "imported global Real inner product silently used canonical dot: {inner} / {innerPrefix}"
