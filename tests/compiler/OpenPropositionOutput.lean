import tests.support.OpenPropositionFixture

open Lean LeanPrint LeanPrint.Compiler OpenPropositionFixture

run_elab do
  let result ← localDefinition
  let #[binding] := result.declaration.context | throwError "Missing local definition"
  let some equation := binding.formula.equation | throwError "Local definition has no displayed equation"
  unless equation.rhs.tex == "7" && binding.tex.endsWith " := 7" do
    throwError "Local definition's value is not displayed"

run_elab do
  let result ← shadowed
  let .formula body := result.declaration.original.body | throwError "Expected atomic equation"
  unless body.tex == "x = (x)_{1}" do
    throwError "Distinct locals look identical: {body.tex}"
  let #[a, b] := result.declaration.original.context | throwError "Missing locals"
  unless a.id != b.id && a.name == "x" && b.name == "x" do
    throwError "Naming changed binding identity or source names"

run_elab do
  let result ← macroClaim
  unless (result.declaration.original.htmlMacros.getObjValAs? String "\\claimNumber").toOption == some "7" do
    throwError "Proposition dropped its browser macro"
  let reference ← compileDeclaration {name := ``named, occurrenceId := "declaration"}
  unless result.declaration.original.htmlMacros == reference.declaration.original.htmlMacros do
    throwError "Proposition and declaration vocabulary disagree"
  let env ← getEnv
  let overridden := views.addEntry env (`htmlMacro ++ Name.mkSimple "\\claimNumber",
    {kind := "htmlMacro", tex := "8"})
  let other ← withEnv overridden macroClaim
  unless (other.declaration.original.htmlMacros.getObjValAs? String "\\claimNumber").toOption == some "8" &&
      (result.declaration.original.htmlMacros.getObjValAs? String "\\claimNumber").toOption == some "7" do
    throwError "Captured proposition macros leaked across environments"

run_elab do
  let result ← ordinary
  let .formula body := result.declaration.original.body | throwError "Expected atomic equation"
  let #[binding] := result.declaration.original.context | throwError "Missing local"
  unless ((body.fragments.flatMap localTargets).filter (· == binding.id)).size == 2 do
    throwError "Proposition lost local navigation occurrences"
  unless !(← getOptions).getBool `LeanTeX.navigation false do
    throwError "Navigation option escaped compilation"

-- Browser tests execute this source with a temporary destination, so they test
-- freshly compiled packets rather than hand-authored or cached JSON snapshots.
run_elab do
  if let some path ← IO.getEnv "LEANPRINT_OPEN_PROPOSITION_OUTPUT" then
    let packets ← #[localDefinition, shadowed, macroClaim, ordinary].mapM fun action => do
      return (← action).toJson
    IO.FS.writeFile path (toJson packets |>.compress)
