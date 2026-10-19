import LeanPrint.Presentation
import LeanPrint.Compile
import LeanPrint.Core.Decode
import Mathlib.Topology.MetricSpace.HolderNorm

-- The actual Mathlib declaration and the presentation annotations used by CKN.
attribute [local tex_expand] HolderWith
attribute [local tex_notation r"[@f@]_{C^{@r@}(@X@)}"] eHolderNorm

open Lean Elab Command in
run_cmd do
  let context ← liftCoreM <| withOptions (·.setBool `LeanTeX.navigation true) <|
    LeanPrint.Compiler.capturePresentationContext #[``eHolderNorm]
  let result ← liftTermElabM <| LeanPrint.Compiler.compileDeclarations
    #[{name := ``eHolderNorm, occurrenceId := "holder", title := some "Hölder seminorm"}]
    "Hölder seminorm" (context := some context)
  let some declaration := result.declarations[0]? | throwError "Missing eHolderNorm"
  unless declaration.original.id == "eHolderNorm" do throwError "Wrong declaration"
  unless declaration.contextRows.map (·.label) == #["Given"] do
    throwError "Interleaved context repeated category headings"
  unless (declaration.contextRows.flatMap (·.bindings)).map (·.id) ==
      declaration.context.map (·.id) do throwError "Binder order changed"
  unless declaration.context.size == 6 && (declaration.context.filter (·.isProp)).size == 2 do
    throwError "A parameter or metric-space hypothesis disappeared"
  let some equation := declaration.equation | throwError "Missing defining equation"
  unless equation.tex.contains "\\inf\\left\\{" && equation.tex.contains "\\middle|" &&
      equation.tex.contains "\\forall" && equation.tex.contains "d_{\\mathrm{ext}}" &&
      !equation.tex.contains "\\begin{aligned}" do
    throwError "Expected a compact, fully expanded constrained infimum: {equation.tex}"
  unless result.planned.coverage.fallback.isEmpty do throwError "Unexpected Lean fallback"
  unless equation.equation.any (!·.rhs.fragments.isEmpty) do
    throwError "Lost hover/navigation fragments"
  discard <| ofExcept <| LeanPrint.Core.decodePlan result.toJson
  if let some path ← IO.getEnv "LEANPRINT_HOLDER_PLAN" then
    IO.FS.writeFile path (result.toJson.pretty ++ "\n")
