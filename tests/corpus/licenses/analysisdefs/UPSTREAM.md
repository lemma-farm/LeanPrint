# Vendored LeanTeX core

Upstream: <https://github.com/kmill/LeanTeX>

Commit: `d66db4582b6cb4d9fa0b6309168103a248a5fd46`

License: Apache 2.0, reproduced in `LICENSE`.

Included modules: `Defs`, `Basic`, `LatexChar`, `MkAppN`, `RuleSyntax`, and
`Builtins`. Widget and interactive commands are not needed by this renderer.

Compatibility changes for AnalysisDefs' Lean `v4.35.0-rc2`:

- `Defs.lean`: separate ordinary, modest and automatic delimiter sizing from
  precedence grouping. Scripts no longer accumulate height through enclosing
  expressions; stacked fractions retain automatic sizing.

- `Builtins.lean`: replace the old list-valued `String.split` call with
  `String.splitOn "_"`.
- `RuleSyntax.lean`: replace three quoted `aux_def latex_pp_rule` declarations
  with `def latex_pp_rule`. The enclosing syntax quotation/expander supplies
  distinct hygienic names; the old quoted `aux_def` syntax is not accepted by
  this toolchain. Registration and dispatch are unchanged.

One additional binder-consistency fix is applied in `Builtins.lean`: lambda,
forall, existential and dependent-pair binder names use the registered free-variable
printer, just like occurrences of those variables. Lambda names are captured while
their local declarations are in scope. This prevents local aliases from renaming a
variable's uses while leaving its binder unchanged; it adds no vocabulary or
mathematical display convention. Trailing whitespace in `Defs.lean` is normalized. All other vendored lines match upstream. All added mathematical presentation rules live in `../Math.lean`; paper vocabulary lives in its annotated Lean source.

The shared engine also supports an opt-in `LeanTeX.leanFallback` option: unknown
expressions use Lean's pretty-printer with escaped source text. Strict export
remains the default. Both PDF and LiveVerso consume this same engine.
