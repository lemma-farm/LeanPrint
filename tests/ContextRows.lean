import LeanPrint.Core.Decode

open Lean LeanPrint.Core

private def x : Binding := {
  id := "x", name := "x", type := {tex := "X"},
  display := {tex := "x : X", references := #["x"]}}
private def h : Binding := {
  id := "h", name := "h", kind := .hypothesis,
  type := {tex := "P(x)", references := #["x"]},
  display := {tex := "P(x)", references := #["x"]}}
private def y : Binding := {
  id := "y", name := "y",
  type := {tex := "Y(x,h)", references := #["x", "h"]},
  display := {tex := "y : Y(x,h)", references := #["x", "h", "y"]}}
private def decl : LeanPrint.Core.Declaration := {
  id := "dependent", title := "Dependent context",
  kind := .definition, context := #[x, h, y],
  body := .formula {tex := "f(x,h,y)", references := #["x", "h", "y"]}}

#guard (validateDeclaration decl).isOk
#guard !(validateDeclaration {decl with context := #[x, y, h]}).isOk
#guard (planDeclaration decl).contextRows.map (·.label) == #["Given"]
#guard ((planDeclaration decl).contextRows.flatMap (·.bindings)).map (·.id) == #["x", "h", "y"]
#guard (planDeclaration decl {contextLabel := "Fix"}).contextRows.map (·.label) == #["Fix"]
#guard (planDeclaration {decl with context := #[x, h]}).contextRows.map (·.label) ==
  #["Parameters", "Hypotheses"]
#guard (planDeclaration {decl with context := #[]}).contextRows.isEmpty
#guard (decodePlan (plan {title := "Context", blocks := #[.declaration decl]}).toJson).isOk
