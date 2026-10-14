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
