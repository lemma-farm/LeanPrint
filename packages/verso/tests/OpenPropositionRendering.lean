import tests.support.OpenPropositionFixture
import LeanPrintVerso.TeXBody

open Lean LeanPrint OpenPropositionFixture LeanPrintVerso.TeXBody

run_elab do
  let result ← localDefinition
  let rendered ← ofExcept <| renderWithTrace result.compilation.planned
  let tex := rendered.asString
  unless (tex.splitOn "chosen \\in \\mathbb{N} := 7").length == 2 do
    throwError "Native context omitted or duplicated the local defining value: {tex}"
  -- A standalone statement fragment intentionally excludes its outer context.
  let fragment ← ofExcept <| renderStatement result.compilation.planned "local-definition"
  unless (fragment.block.asString.splitOn ":=").length == 1 do
    throwError "Statement fragment duplicated its host-owned context"

run_elab do
  let result ← shadowed
  let fragment ← ofExcept <| renderStatement result.compilation.planned "shadowed"
  unless (fragment.block.asString.splitOn "x = (x)_{1}").length == 2 do
    throwError "Native statement merged distinct variables"
  let rendered ← ofExcept <| renderWithTrace result.compilation.planned
  unless (rendered.asString.splitOn "(x)_{1} \\in \\mathbb{N}").length == 2 do
    throwError "Native context disagrees with the statement's names"
