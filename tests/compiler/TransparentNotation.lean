import LeanPrint.Compiler

open Lean Elab Command Term LeanPrint LeanPrint.Compiler

namespace TransparentNotation

@[tex_notation "F(@x@,@y@)"] def f (x y : Nat) : Nat := x + y

local notation "visiblePlain" => f
@[renders_as "ZERO"] local notation "visibleRendered" => (0 : Nat)

@[renders_transparently] local notation "alias" => f
@[renders_transparently] local notation "composite(" x ")" => f x 2

section
variable (n : Nat)
@[renders_transparently] local notation "captured" => n
example : captured = n := rfl
end

namespace Scoped
@[renders_transparently] scoped infixl:65 " ⋄ " => f
end Scoped

open scoped Scoped
example : (1 ⋄ 2) = f 1 2 := rfl

elab "#check_transparent_notation" : command => do
  let env ← getEnv
  let sources := sourceEntries.getState env
  let marked := sources.filter (·.rendersTransparently)
  unless marked.size == 4 && marked.all (·.kind == "notation") do
    throwError "Transparent notation source metadata was lost"
  for source in marked do
    unless source.source.contains "renders_transparently" &&
        (authoredSpans.getState env).any (fun saved =>
          saved.rendersTransparently && saved.offset == source.offset && saved.source == source.source) do
      throwError "The original marked notation source was not retained"
  let reference ← referenceDocument "Source evidence"
  let referenceEntries ← ofExcept <| reference.getObjValAs? (Array Json) "declarations"
  for source in marked do
    unless referenceEntries.any (fun value =>
        (value.getObjValAs? String "source").toOption == some source.source) do
      throwError "Reference export omitted transparent notation"
  let context ← liftCoreM <| capturePresentationContext #[``f]
  let compiled ← compileSourceDocument #[context] "Automatic document"
  let notations := compiled.declarations.filter (·.original.sourceKind == "notation")
  unless notations.size == 2 && notations.all (fun declaration =>
      declaration.original.source.any (fun source => !source.text.contains "renders_transparently")) do
    throwError "Automatic selection changed plain/rendered notation or retained transparent notation"
  liftTermElabM do
    for source in marked do
      let explicit ← compileSourceEntry source s!"explicit/{source.offset}" (context := some context)
      unless explicit.declaration.original.kind == .literal &&
          explicit.declaration.original.source.any (·.text == source.source) do
        throwError "Explicit source compilation omitted transparent notation"
    withOptions (·.setBool `LeanTeX.navigation true) do
      for (aliasSyntax, directSyntax) in #[
          (← `(term| alias 1 2), ← `(term| f 1 2)),
          (← `(term| alias 1), ← `(term| f 1)),
          (← `(term| composite(1)), ← `(term| f 1 2)),
          (← `(term| 1 ⋄ 2), ← `(term| f 1 2))] do
        let aliasExpr ← elabTerm aliasSyntax none
        let directExpr ← elabTerm directSyntax none
        synthesizeSyntheticMVarsNoPostponing
        let aliasExpr ← instantiateMVars aliasExpr
        let directExpr ← instantiateMVars directExpr
        unless ← Meta.isDefEq aliasExpr directExpr do
          throwError "Transparent notation changed Lean meaning"
        let (actual, actualState) ← ((renderTex aliasExpr).run {}).run {}
        let (expected, expectedState) ← ((renderTex directExpr).run {}).run {}
        -- Eta expansion allocates fresh local binder IDs; declaration targets
        -- and reference occurrences must still agree with the direct expression.
        unless actual.plain == expected.plain && actual.plain.contains "F" &&
            actualState.references.toList == expectedState.references.toList &&
            actualState.references.contains ``f && actualState.nextOccurrence == expectedState.nextOccurrence do
          throwError "Transparent application {aliasSyntax} changed mathematics or references"

#check_transparent_notation

/-- error: Duplicate renders_transparently annotation -/
#guard_msgs in
@[renders_transparently, renders_transparently] local notation "duplicateMarker" => f

/-- error: renders_transparently cannot be combined with renders_as -/
#guard_msgs in
@[renders_transparently, renders_as "BAD"] local notation "conflictLeft" => f

/-- error: renders_transparently cannot be combined with renders_as -/
#guard_msgs in
@[renders_as "BAD", renders_transparently] local notation "conflictRight" => f

end TransparentNotation
