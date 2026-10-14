import LeanPrint.Export

open Lean Elab Command Term

set_option LeanPrint.compact true

-- A let can end in a function value. Its lambda is a complete formula leaf in
-- the logical presentation, so compact evidence must retain that leaf's TeX.
run_elab do
  let expr ← elabTerm (← `(term| (let x : Nat := 1; fun y : Nat => x + y))) none
  synthesizeSyntheticMVarsNoPostponing
  let (raw, _) ← ((LeanPrint.expression (← instantiateMVars expr)).run {}).run {}
  let tree := LeanPrint.Document.logicalTree raw
  let .ok "let" := tree.getObjValAs? String "kind"
    | throwError "Expected an authored let in the compact logical tree"
  let .ok body := tree.getObjVal? "body"
    | throwError "Missing compact let body"
  let .ok leaf := body.getObjVal? "expr"
    | throwError "Expected the function value as a formula leaf"
  let .ok "lambda" := leaf.getObjValAs? String "kind"
    | throwError "Expected lambda formula leaf"
  let .ok tex := leaf.getObjValAs? String "tex"
    | throwError "Lambda formula has no printed TeX"
  if tex.trimAscii.toString.isEmpty then
    throwError "Compact logical lambda erased its visible mathematical formula"

namespace CompactLambda

def silent : Nat := 1

end CompactLambda

-- A printer rule returning no glyphs is still a complete expression. Export
-- must issue an explicit typed generated-Lean fallback from that expression.
open LeanTeX in
latex_pp_const_rule CompactLambda.silent := pure (LatexData.atomString "")

run_elab do
  let expr ← elabTerm (← `(term| CompactLambda.silent)) none
  synthesizeSyntheticMVarsNoPostponing
  let (raw, _) ← ((LeanPrint.expression (← instantiateMVars expr)).run {}).run {}
  let .ok source := raw.getObjValAs? String "leanSource"
    | throwError "Empty printer result has no generated Lean fallback"
  let .ok tex := raw.getObjValAs? String "tex"
    | throwError "Empty printer result has no visible TeX"
  if source.isEmpty || tex.isEmpty then
    throwError "Empty printer result escaped as blank presentation"
  let .ok fragments := raw.getObjValAs? (Array Json) "fragments"
    | throwError "Empty printer result has no structured fallback"
  if fragments.isEmpty ||
      (fragments[0]!.getObjValAs? String "kind").toOption != some "fallback" then
    throwError "Empty printer result was not typed as a fallback"

-- The same omission must be caught at the recursive printer boundary. The
-- lambda itself has nonempty syntax, but its operand still needs typed evidence.
run_elab do
  let expr ← elabTerm (← `(term|
    (let x : Nat := 1; fun y : Nat => CompactLambda.silent + x + y))) none
  synthesizeSyntheticMVarsNoPostponing
  let (raw, _) ← ((LeanPrint.expression (← instantiateMVars expr)).run {}).run {}
  let tree := LeanPrint.Document.logicalTree raw
  let .ok body := tree.getObjVal? "body"
    | throwError "Missing nested fallback body"
  let .ok leaf := body.getObjVal? "expr"
    | throwError "Missing nested fallback formula"
  let .ok sources := leaf.getObjValAs? (Array String) "fallbackSources"
    | throwError "Nested blank printer result lost typed fallback sources"
  if !sources.any (fun source => source.contains "silent") then
    throwError "Nested blank operand lost its generated Lean identity"
  let .ok leanSource := leaf.getObjValAs? String "leanSource"
    | throwError "Composed fallback lacks the scoped lambda source"
  if leanSource.isEmpty then
    throwError "Composed fallback source was empty"
