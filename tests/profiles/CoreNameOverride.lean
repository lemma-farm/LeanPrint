import LeanPrint.LocalNames

open Lean LeanTeX
-- Like a mathematical profile, this module depends on the shared naming layer
-- and installs its own printer before the host imports the compiler.
latex_pp_rules (kind := fvar)
  | .fvar _ => return LatexData.atomString "\\mathit{profile}"
