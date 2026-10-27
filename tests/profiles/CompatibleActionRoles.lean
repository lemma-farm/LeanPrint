import LeanPrint.Presentation

open Lean Meta Elab Command Term LeanTeX

private def contains (s part : String) : Bool := (s.splitOn part).length > 1

/- The carrier is already in the surrounding context. Its lone compatibility
instance must be a structural premise, while the actual class type remains a
collection of structures. The native exporter separately preserves any instance
whose identity appears in displayed mathematics. -/
private def checkUncovered (stx : Syntax) (explicit : Bool) (word : String) :
    CommandElabM Unit := liftTermElabM do
  let e ← elabTerm stx none
  synthesizeSyntheticMVarsNoPostponing
  lambdaTelescope (← instantiateMVars e) fun xs _ => do
    let selected :=  xs.back!
    let type ← inferType selected
    let raw ← runLatexPP type {}
    unless contains raw.latex.1 "NormedActions" && !raw.isFallback do
      throwError "A first-class compatible-action type lost its collection meaning: {raw.latex.1}"
    let groups ← ((LeanPrint.SpaceHierarchy.spaceBinderGroups #[(selected, true)]).run {}).run' {}
    if explicit then
      unless groups.isEmpty do throwError "An explicit structure value became an ambient premise"
    else
      let some group := groups[0]? | throwError "Missing structural-premise group"
      unless groups.size == 1 && group.start == 0 && group.count == 1 &&
          contains group.tex.plain word && !contains group.tex.plain "NormedActions" do
        throwError "An ungrouped ambient compatibility instance lost its predicate: {groups.map (·.tex.plain)}"

run_cmd do
  checkUncovered (← `(term| fun (E : Type) [NormedAddCommGroup E] [m : NormedSpace ℝ E] => True))
    false "is a normed vector space over"
  checkUncovered (← `(term| fun (E : Type) [SeminormedAddCommGroup E] [m : NormedSpace ℝ E] => True))
    false "is a seminormed vector space over"
  checkUncovered (← `(term| fun (E : Type) [NormedAddCommGroup E] (m : NormedSpace ℝ E) => True))
    true ""

run_cmd liftTermElabM do
  let e ← elabTerm (← `(term| fun (E : Type) [NormedAddCommGroup E] =>
    NormedSpace ℂ E → NormedSpace ℂ E)) none
  synthesizeSyntheticMVarsNoPostponing
  let data ← runLatexPP (← instantiateMVars e) {}
  unless contains data.latex.1 "NormedActions" && !contains data.latex.1 "is a normed vector space over" &&
      !data.isFallback do
    throwError "A nested first-class structure type was replaced by predicate prose: {data.latex.1}"

run_cmd liftTermElabM do
  let e ← elabTerm (← `(term| fun (E : Type) [NormedAddCommGroup E] [CompleteSpace E]
    [m : NormedSpace ℂ E] [n : NormedSpace ℂ E] => True)) none
  synthesizeSyntheticMVarsNoPostponing
  lambdaTelescope (← instantiateMVars e) fun xs _ => do
    let groups ← ((LeanPrint.SpaceHierarchy.spaceBinderGroups (xs.map (·, true))).run {}).run' {}
    let some group := groups.find? (fun g => g.start == 0 && g.count == xs.size)
      | throwError "Missing complete compatible-structure telescope group"
    let text := group.tex.plain
    unless contains text ";\\allowbreak\\;m" && contains text ";\\allowbreak\\;n" &&
        contains text "NormedActions" && !contains text "satisfying" do
      throwError "Compatible structure names were conditions instead of universally introduced data: {text}"

    let introduced ← ((LeanPrint.SpaceHierarchy.spaceBinderIntroductions
      (xs.map (·, true)) group).run {}).run' {}
    unless introduced.size == 3 && introduced.contains xs[0]!.fvarId! &&
        introduced.contains xs[3]!.fvarId! &&
        introduced.contains xs[4]!.fvarId! && !introduced.contains xs[1]!.fvarId! &&
        !introduced.contains xs[2]!.fvarId! do
      throwError "The actual named compatible actions lost their introduction certificate"
    for i in [3,4] do
      let some alternative := groups.find? (fun g => g.start == i && g.count == 1)
        | throwError "A covered structure lacks its safe singleton fallback"
      let introductions ← ((LeanPrint.SpaceHierarchy.spaceBinderIntroductions
        (xs.map (·, true)) alternative).run {}).run' {}
      unless introductions.isEmpty do
        throwError "An anonymous structural fallback was certified as a named introduction"

    let different := { group with tex := group.tex ++ Tex.text " changed group" }
    let foreign ← ((LeanPrint.SpaceHierarchy.spaceBinderIntroductions
      (xs.map (·, true)) different).run {}).run' {}
    unless foreign.isEmpty do
      throwError "A different same-span group borrowed the typed introduction certificate"
