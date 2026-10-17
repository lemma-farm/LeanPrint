import LeanPrint.Core.Decode

open Lean LeanPrint.Core

/- A parent introduces a component used by a later parent and an own-field
presentation. Hiding the expansion must preserve those identities in evidence. -/
private def inherited : Field := {
  id := "Parent.x", name := "x", binderId := some "inherited/x"
  binding := {tex := "x : X", references := #["inherited/x"]}
  type := .formula {tex := "X"} }

private def inheritedCondition : Field := {
  id := "Parent.condition", name := "condition", isProp := true, binderId := some "inherited/proof"
  binding := {tex := "P(x)", references := #["inherited/x"]}
  type := .formula {
    tex := "", leanFallback := some "unknown_condition x", references := #["inherited/x"]} }

private def own : Field := {
  id := "Child.extra", name := "extra", isProp := true
  doc := "A condition added by the child."
  binding := {tex := "Q"}, type := .formula {tex := "Q"} }

private def child : LeanPrint.Core.Declaration := {
  id := "Child", title := "Child", kind := .structure, body := .formula {tex := "Child"}
  fields := #[own]
  fieldPresentation := #[{own with type := .formula {tex := "Q(x)", references := #["inherited/x"]}}]
  parents := #[{
    name := "Parent", type := {tex := "Parent"}
    components := some {tex := "(x)", references := #["inherited/x"]},
    fields := #[inherited, inheritedCondition]},
    {name := "DependentParent", type := {tex := "R(x)", references := #["inherited/x"]}}] }

private def document : Document := {title := "Parent references", blocks := #[.declaration child]}

def main : IO Unit := do
  IO.ofExcept <| validateDeclaration child
  let reference := plan document {fieldDescriptions := .display}
  let expanded := plan document {fieldDescriptions := .display, expandInheritedFields := true}
  let referenceDecl := (reference.blocks.flatMap PlannedBlock.declarations)[0]!
  unless referenceDecl.parents.all (·.fields.isEmpty) && referenceDecl.fields.size == 1 &&
      referenceDecl.original.parents[0]!.fields.size == 2 do
    throw <| IO.userError "Parent presentation lost evidence or repeated inherited fields"
  let ordinary := planDeclaration {child with parents := #[], fieldPresentation := #[]}
    {fieldDescriptions := .display}
  unless referenceDecl.fieldsLabel == "New fields" &&
      referenceDecl.fields[0]!.presentation.caption == "extra" &&
      referenceDecl.fields[0]!.presentation.description == own.doc &&
      toJson referenceDecl.fields[0]!.presentation == toJson ordinary.fields[0]!.presentation do
    throw <| IO.userError "New fields must keep the same names and descriptions as ordinary fields"
  unless reference.coverage.fallback.isEmpty && expanded.coverage.fallback.size == 1 do
    throw <| IO.userError "Fallback coverage does not describe the selected presentation"
  for p in #[reference, expanded] do
    let decoded ← IO.ofExcept <| decodePlan p.toJson
    unless decoded.toJson == p.toJson &&
        (decoded.blocks.flatMap PlannedBlock.declarations)[0]!.parents[0]!.original.fields.size == 2 do
      throw <| IO.userError "Round-trip lost inherited binder evidence"
  IO.FS.createDirAll "output/structure-presentation"
  IO.FS.writeFile "output/structure-presentation/reference.json" reference.toJson.pretty
  IO.FS.writeFile "output/structure-presentation/expanded.json" expanded.toJson.pretty
  IO.println "Parent references: own fields, inherited scope, evidence and visible fallback accounting pass"
