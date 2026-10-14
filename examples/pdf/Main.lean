import LeanPrint.Compiler
import LeanPrintVerso.Examples.Article

/-! A small complete consumer: Lean theorem → checked declaration plan →
Verso-native TeX → the example article template. The shell runs LuaLaTeX.
Run from packages/verso after building the optional package; see README.md. -/

theorem sample_reflexivity (n : Nat) : n = n := rfl

open Lean Elab Term LeanPrint

run_elab do
  let compiled ← Compiler.compileDeclaration {
    name := ``sample_reflexivity
    occurrenceId := "example/reflexivity"
    title := some "Reflexivity" }
  let tex ← ofExcept <| LeanPrintVerso.Examples.Article.render compiled.compilation.planned
  IO.FS.createDirAll "output"
  IO.FS.writeFile "output/example.tex" tex
  IO.FS.writeFile "output/example.plan.json" (compiled.toJson.pretty ++ "\n")
