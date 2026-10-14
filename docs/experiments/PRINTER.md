# Structured expression printer

The vendor printer now carries `LeanTeX.Tex` through the complete `LatexData`
composition API. The tree contains plain text, concatenation, semantic reference
nodes, and explicit generated-Lean fallback nodes. `Atom` and `Row` still own
binding power and script placement. Fractions, delimiters, scripts and
intercalation compose the tree without flattening its children.

`SemanticReference` contains an actual elaborated identity and a printer-run-local
occurrence number. Constants retain their `Name`; free variables retain their
`FVarId`; literals and other expressions retain their `Expr`. Identical spelling
is not an identity test. Repeated occurrences share an entity identity while
receiving different occurrence numbers. A downstream adapter chooses portable
IDs and destination information from these typed values. `referenceId` encodes
`Name` constructor tags, component boundaries and Unicode scalar values into
digits and underscores; it does not use ambiguous displayed name spelling.

`LatexData.render : Tex × Nat` is the compositional interface.
`LatexData.latex : String × Nat` and `Tex.plain` are explicitly lossy terminal
projections. `LatexData.atomText` and `ofText` accept structured input. `tex!`
uses Lean's ordinary interpolated-string parser, preserving `Tex` and
`LatexData` interpolants through `ToTex`; plain scalar interpolants become text.
There is deliberately no `ToString Tex` instance, so accidentally feeding a
structured operand into `s!` is a type error.

`runLatexPP` returns `LatexData`; legacy `run_latexPP` returns terminal text.
With the navigation option enabled, `latexPP` adds semantic ownership directly.
It never emits `htmlData` or any other hidden identity marker. HTML wrappers
belong to the terminal HTML consumer. Generating final plain TeX cannot change
identity because that projection is no longer used to recover semantic facts.

`defaultLatexPP` records its generated Lean source in `Tex.fallback` independently
of terminal interpretation. Its presentation is always escaped `\LeanCode`
so generated source can safely appear inside a composed mathematical operand. `Tex.hasFallback`, `fallbackSources` and
`LatexData.isFallback` expose this fact without searching output text. A composed
result can contain a fallback leaf; the compiler should use the original whole
expression when it needs whole-expression generated Lean source.

`capturePrinterSnapshot` records active expression and application dispatcher
registrations as checked declaration names and keys, preserving exact dispatch
order within each key and respecting erasures. `restorePrinterSnapshot` resolves
those checked declarations in the consuming environment and replaces both scoped
extension states. No callback closure or environment is serialized; no global
callback table is changed. The compiler captures this snapshot together with
its other presentation registries for each selection.

## Verification

`tests/printer_structure/Structure.lean` checks:

- Two constants both printed as `x` retain distinct constant identities.
- Two nested binders both printed as `x` retain distinct `FVarId` values.
- Repeated uses of one binder have equal semantic identity and distinct occurrence numbers.
- Fraction and superscript construction retain every child owner and emit no marker strings.
- Later expression and application rules do not affect restored earlier snapshots.
- Snapshot restoration preserves dispatch order within every key and does not resurrect erased rules.
- Generated Lean fallback provenance survives ordinary composition independently of the legacy fallback option, using safe escaped generated-source typography.

The test and vendor modules passed with Lean v4.35.0-rc2 using a small private
output directory and existing toolchain artifacts, without a copied dependency
or build tree. Compiler/profile migration and browser target verification are
separate integration checks; this local test does not assert their completion.

## Expression-driven physical layouts

The mathematical profile now exposes `PredicateLayout` and `predicateLayout` for
set predicates. The tree retains universal/existential scope and implication
continuations, and opens actual Lean binders while producing structured `Tex`
leaves. It flattens only conjunction nodes; disjunction, negation, and named
predicates remain leaves. Explicit metadata, authored head names, and actually matching
notation rules remain opaque and use the ordinary printer on the original
expression. A proof-dependent arrow remains a named universal binder. `setComprehensionTex` is the shared physical projection for these
predicates and the parameter-jet indexed image. It can place the element above
the conditions without recovering any structure from rendered text.

The same producer keeps constructor fields and local definitions on explicit
rows. `additiveRows` follows only the left spine of actual addition/subtraction
applications; right operands retain their precedence protection. A numerator
with at least three such terms uses these rows inside its fraction. Explicit
metadata, authored names/notation, and nonambient dictionaries retain their
ordinary printers. No algebraic reassociation or source-domain inference is
performed. Multiplication and prose relation boundaries carry explicit TeX
break opportunities. The native TeX consumer owns `PrintDisplay` and `breqn`;
the mathematical profile's preamble supplies mathematical macros only.

Validation at the source-freeze checkpoint:

- `PredicateLayout.lean`: eight logical scope cases, repeated local-identity
  preservation, and five additive-spine cases including right-nested
  subtraction, a local dictionary, and an authored operator alias. Four further
  tests compare exact ordinary output for leaf/whole-connective explicit Prop
  ascriptions, custom conjunction notation, and an authored conjunction name.
- `CoarsePredicate.lean`: all four actual weighted solution/subsolution source
  predicates retain their quantifiers, implications, conjunctions, integrals,
  and integrability clauses. Substituting the exact generated formulas into
  both full Coarse De Giorgi documents gives zero overfull, missing-glyph, or
  mdframed warnings with the native physical row fix.
- `NavierLayout.lean`: the actual `PaperOuterAppendix.fromFields` expression
  contains constructor, local-definition, and additive-numerator row boundaries;
  actual curl and reference-bounds formulas are emitted for independent PDF
  verification. These probes reuse compiled source dependencies and compile
  changed printer modules in an automatically cleaned private directory.

The vendor modules and all five changed profile modules passed private Lean
compilation with these probes and no panic diagnostics. Full fresh target
exports and their strict PDF checks remain the coordinating task's release gate;
this checkpoint does not claim those runs have completed.

### Captured-context regression

The first direct-definition Coarse probes did not replay declaration selection
state. A fresh target export exposed the difference: upstream Coarse had two
local `forallE` notation rules captured at selection, whereas the final imported
environment no longer contained them. Treating the shared expression kind as
proof of a match incorrectly made unrelated quantifiers opaque and left the
old wide rows. The Mathlib Coarse target did not have this captured state.

Both layout guards now use `LeanPrint.hasMatchingNotation`, which shares the
native notation printer's typed pattern and resolved-operand matcher. Captured
state is unchanged. `CapturedPredicate.lean` replays every captured presentation
component and invokes the production declaration exporter for all four actual
Coarse definitions; the upstream two fail before this repair and pass after it.
`PredicateExport.lean` additionally captures an unrelated local Nat-quantifier
notation while selecting an Int-quantifier set, then exports after the local
scope closes through `#export_document` to both pretty and canonical plans.
`verify_predicate_export.py` checks 14 assertions, including the unrelated
quantifier's scope, the matching positive control's authored `ALLNAT` output,
and exact formula retention in the canonical display. These tests passed
alongside the previous authored-metadata, scope, identity, arithmetic, and
actual Navier probes in a private build. Fresh full-target export/PDF acceptance
remains required; direct-expression snippets alone do not establish it.

### Constructor function-field boundary and test timing correction

For a constructor with multiple visible fields, an actual lambda field now
places its caption and its unchanged ordinary printer result on separate rows.
Scalar fields and single-visible-field constructors keep their previous layout.
The actual captured `WaveCoefficients.corrected` export changes by exactly one
caption/value break; its 62 reference targets retain the same declarations,
occurrence ordering, and local identity relationships (generated local IDs may
be renamed between runs). Replaying this exact captured formula in the full
Navier document passed two LuaLaTeX passes without overflow or missing glyphs.

The initial private `ConstructorLayout.lean` pass covered the earlier four-case
fixture. A fifth custom-notation case and an invalid optional syntax declaration
were edited while the private command sequence was already running, after this
fixture had been read. The later source hash was incorrectly associated with
that earlier pass. That report did **not** establish a five-case pass. The
coordinated shared run correctly exposed the syntax error; its original failure
is retained in `output/acceptance/corpus-focused-typed-final/07-ConstructorLayout.log`.

The fixture-only repair makes the expected marker a required argument. A fresh
read-only Lean run passes all five cases, recording identical before/after
SHA-256 `214fb155305f78f4ef9dd660afa589cb80f055da3012fe17189299931971a83c`
and exit 0 in `output/acceptance/constructor-caption-fixture-repair.log`.
No producer source changed for this repair. The coordinating corpus task's
final five-case run remains the required shared release evidence; the earlier
private result must not be relabeled as that run.
