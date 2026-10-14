import LeanPrintProofWidgets

open Lean Meta Elab Command Term ProofWidgets

elab "check_leanprint_proofwidgets" : command => do
  liftTermElabM do
    let e ← Term.elabTerm (← `(term| (2 + 2 : Nat))) none
    synthesizeSyntheticMVarsNoPostponing
    let e ← Lean.instantiateMVars e
    let expected ← ((LeanPrint.render e).run {}).run' {}
    unless expected.contains '2' && expected.contains '+' do
      throwError "Expected arithmetic notation for 2 + 2, got {expected}"
    let html ← LeanPrintProofWidgets.presenter.present e
    let .component _ _ props _ := html |
      throwError "LeanPrint presenter did not return a MathJax component"
    let (json, _) := props.run {}
    let contents := (json.getObjValAs? String "contents").toOption.getD ""
    unless contents == "$$" ++ expected ++ "$$" do
      throwError "LeanPrint presenter changed the compiler output"
    withLocalDeclD `x (mkConst ``Nat) fun x => do
      let localExpr := mkApp2 (mkConst ``Nat.add) x (.lit (.natVal 2))
      let localHtml ← LeanPrintProofWidgets.presenter.present localExpr
      let .component _ _ localProps _ := localHtml |
        throwError "LeanPrint presenter lost the local expression context"
      let (localJson, _) := localProps.run {}
      let localContents := (localJson.getObjValAs? String "contents").toOption.getD ""
      unless localContents.contains 'x' && localContents.contains '2' do
        throwError "Local binder not present in mathematical output: {localContents}"

check_leanprint_proofwidgets
