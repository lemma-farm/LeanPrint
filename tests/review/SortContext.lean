import LeanPrint.Mathematics

open Lean Meta Elab Command Term

universe u

-- A sort denotes the collection, whereas a binder introduces one member.
run_cmd liftTermElabM do
  for (level, expected) in #[(Level.zero, "\\text{Propositions}"),
      (Level.succ .zero, "\\text{Sets}"),
      (Level.succ (.param `u), "\\text{Sets}"),
      (Level.param `u, "\\mathbf{Sort}"),
      (Level.imax (.param `u) .zero, "\\text{Propositions}")] do
    let actual ← LeanTeX.run_latexPP (mkSort level) {}
    unless actual == expected do
      throwError "Wrong sort name: expected {expected}, got {actual}"
  for (level, expected) in #[(Level.zero, "X\\text{ a proposition}"),
      (Level.succ .zero, "X\\text{ a set}"),
      (Level.succ (.param `u), "X\\text{ a set}"),
      (Level.param `u, "X : \\mathbf{Sort}")] do
    withLocalDeclD `X (mkSort level) fun x => do
      let actual := (← ((LeanPrint.renderBinding x).run {}).run' {}).plain
      unless actual == expected do
        throwError "Wrong sort binder: expected {expected}, got {actual}"

elab "#sort_context " t:term " contains " "[" pieces:str,* "]" : command =>
  liftTermElabM do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let originalType ← inferType e
    let actual ← LeanTeX.run_latexPP e {}
    for piece in pieces.getElems do
      unless actual.contains piece.getString do
        throwError "Expected {piece.getString} in {actual}"
    if actual.contains "a proposition" || actual.contains "a set" then
      throwError "A type expression was rendered as an individual object: {actual}"
    unless (← inferType e) == originalType do
      throwError "Rendering changed the elaborated type"

#sort_context (ℕ → Set ℝ → Prop)
  contains ["\\mathbb{N}", "\\mathcal P", "\\to \\text{Propositions}"]
#sort_context (Prop → Prop) contains ["\\text{Propositions} \\to \\text{Propositions}"]
#sort_context ((ℕ → Prop) → Prop) contains ["\\text{Propositions}) \\to \\text{Propositions}"]
#sort_context (ℕ → Type) contains ["\\to \\text{Sets}"]
#sort_context (Set Prop) contains ["\\mathcal P(\\text{Propositions})"]
#sort_context (∀ {P : ℕ → Prop}, P 0 ∨ ¬P 0) contains ["\\text{Propositions}", "\\forall"]
#sort_context (∀ {X : Type u}, X → Prop) contains ["\\text{Sets}", "\\text{Propositions}"]

-- Universe lifts are actual type constructors, not synonyms for their payload.
run_cmd liftTermElabM do
  let lifted ← elabTerm (← `(ULift Prop)) none
  synthesizeSyntheticMVarsNoPostponing
  let actual ← LeanTeX.run_latexPP (← instantiateMVars lifted) {}
  unless actual.contains "ULift" do
    throwError "A universe lift was erased: {actual}"
