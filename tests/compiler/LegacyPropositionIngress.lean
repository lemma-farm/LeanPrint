import LeanPrint.Compiler.Document

open Lean LeanPrint

-- Frozen pre-port input exercises the decoder shared by open propositions.
-- Its independently specified inventory must survive the new ingress API.
run_cmd do
  let raw ← IO.FS.readFile "tests/corpus/golden/analysisdefs/output/predicate-scope.json"
  let input ← ofExcept <| Json.parse raw
  let result ← ofExcept <| Compiler.compileLegacyDocument input
  let #[item] := result.declarations | throwError "Legacy inventory changed"
  unless item.original.id == "scopedAE" && item.original.kind == .definition &&
      result.planned.coverage.accountingComplete do
    throwError "Legacy declaration identity or coverage changed"
