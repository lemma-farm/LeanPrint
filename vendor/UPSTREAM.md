# Vendored LeanTeX core

Upstream: <https://github.com/kmill/LeanTeX>

Commit: `d66db4582b6cb4d9fa0b6309168103a248a5fd46`

License: Apache 2.0, reproduced in `LICENSE`.

Included modules: `Defs`, `Basic`, `LatexChar`, `MkAppN`, `RuleSyntax`, and
`Builtins`. Widget and interactive commands are not needed by this renderer.

The inherited snapshot included compatibility and presentation changes for Lean
`v4.35.0-rc2`, including:

- `Defs.lean`: separate ordinary, modest and automatic delimiter sizing from
  precedence grouping. Scripts no longer accumulate height through enclosing
  expressions; stacked fractions retain automatic sizing.

- `Builtins.lean`: replace the old list-valued `String.split` call with
  `String.splitOn "_"`.
- `RuleSyntax.lean`: replace three quoted `aux_def latex_pp_rule` declarations
  with `def latex_pp_rule`. The enclosing syntax quotation/expander supplies
  distinct hygienic names; the old quoted `aux_def` syntax is not accepted by
  this toolchain. Registration and dispatch are unchanged.

The migrated engine also has a binder-consistency fix in `Builtins.lean`: lambda,
forall, existential and dependent-pair binder names use the registered free-variable
printer, just like occurrences of those variables. Lambda names are captured while
their local declarations are in scope. This prevents local aliases from renaming a
variable's uses while leaving its binder unchanged; it adds no vocabulary or
mathematical display convention. Trailing whitespace in `Defs.lean` is normalized.

This copy was migrated from the working `AnalysisDefs/tools/leanprint/vendor`
snapshot on 2026-10-14. That snapshot contained local uncommitted changes, and
the list above describes known changes rather than a verified minimal diff from
the upstream commit. Reusable mathematical presentation rules now live in
`../packages/mathlib/LeanPrint/Mathematics.lean`; project-specific vocabulary
lives in the AnalysisDefs profile.

The reusable engine now carries a compositional `Tex` tree with semantic
constant/local references, generated-fallback evidence, and scoped printer-rule
snapshots. `Basic.lean`, `Defs.lean`, and `Builtins.lean` contain substantial
new changes for this interface. Unknown expressions retain Lean's generated
pretty source as explicit fallback evidence; clients do not infer it from a
TeX spelling. These changes are part of LeanPrint's fork, not attributed to
the upstream commit.

The application printer also leaves a partially applied function unadorned when
all supplied arguments are already omitted by its implicit/proof-argument policy.
This avoids inventing `f()` for a function symbol. Actual `Unit` applications retain
their dedicated `f()` rule. This repair is a LeanPrint change, not upstream work.
