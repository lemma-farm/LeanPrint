# Rendering underlying-structure instances

Implemented following the user's CKN instance example and the decision to show
useful structural relationships while keeping general instance machinery in its
source view. This is shared Lean compilation/composition, with ordinary formula
projection through the existing browser and native Verso renderers.

This records the initial contract-4 milestone. The subsequent
[declaration attachments change](DECLARATION_ATTACHMENTS.md) replaces its peer
group composition with a true owner/subsection layout and contract 5 for those
composed packets. Singleton relationships still use contract 4.

## Result and boundary

The real frozen CKN source contains:

```lean
instance {d : ℕ} {ν : ℝ} {q : ℝ≥0} {Ω : Set (Space d)} {I : Set ℝ} :
    CoeOut (SuitableWeakSolution ν q Ω I) (NSEData Ω I) :=
  ⟨SuitableWeakSolution.toNSEData⟩
```

`Compiler.compileSourceEntry` presents this as an **Underlying structure** map
`data : S(ν,q,Ω,I) → Data(Ω,I)`, using the actual registered mathematical notation.
All five parameters, the original prose, exact source, definition evidence and
navigation identities remain available. The arrow does not claim injectivity.
The browser retains its source disclosure; PDF rendering uses the same selected
formula. There is no CKN-specific printer rule or renderer branch.

`LeanPrint.Coercions.withProjectionCoercion?` checks a registered `Coe` or
`CoeOut` instance against Lean's structure metadata. Within the instance's
telescope, it verifies that applying the coercion to a fresh receiver is
definitionally equal to one uniquely matching direct subobject projection with
the required target type. Comparison restores metavariable state. Recognition
does not synthesize instances. Eta-expanded projection implementations work.

This first recognizer excludes computed maps, ordinary record fields, composed
parent paths, coercions to functions/sorts, and proposition-valued structures.
Unregistered class-valued definitions do not qualify. Direct `sorry` bodies do
not qualify. Unsupported instance commands retain literal presentation, even
when their targets are type parameters or functions. This is intentionally a
small semantic feature rather than a general instance-to-prose translator.

## Reusable responsibilities

- **Source capture:** retains authored identity separately from generated kernel
  identity. Anonymous names are obtained from newly registered local constants,
  without guessing Lean's naming convention. Named instances retain their real
  identity in either mathematical or literal presentation.
- **Extraction:** emits `Core.ProjectionRelationship` with owner, parent,
  projection, coercion family, source type, target type and map. The three formulas
  use the existing expression printer, binding scope and reference fragments.
  Original definition evidence is retained separately.
- **Planning:** constructs the map signature from those three typed parts, using
  the ordinary formula abstraction. Explicit authored presentations take
  precedence. No defining equation or duplicate notation line is fabricated.
- **Composition:** an owner immediately followed by its relationships is placed
  in an existing editorial group. Occurrences remain separate and fully counted.
  The pass never moves content across prose, a section/inclusion boundary, or an
  authored group. `attachProjectionRelationships := false` disables attachment.
- **Host:** selects commands and maintains snapshots, revisions and occurrence
  identity. A singleton relationship packet remains complete; its typed owner
  lets LiveVerso place it beside the corresponding structure. Multiple occurrences
  require an explicit host choice. LeanPrint does not choose an arbitrary card.
- **Backends:** render the shared plan. Neither the browser nor the Verso TeX
  adapter infers coercion semantics, parses Lean source, or rewrites the map.

The application printer also needed a general correction: when all supplied
arguments are implicit or proof arguments already hidden by its policy, it now
prints the function symbol without invented empty parentheses. The existing
explicit `Unit`-argument rule still prints `u()`. This is documented as a
LeanPrint modification to the vendored LeanTeX engine in `vendor/UPSTREAM.md`.

## Compatibility and adoption

Relationship plans use schema 3, contract **4**. Native and browser decoders
strictly validate the new typed data and existing binding/source invariants.
The original source kind must be `instance`. Each map component must contain
nonblank composable TeX: standalone source-only fallback and equation layouts
cannot be inserted as a type or map expression. Encoded fallback fragments remain
supported and are included in coverage accounting.
Ordinary producer output remains contract 3. Versions 1–3 retain their historical
wire shapes; a version-4 document may also contain ordinary declarations.
Older consumers reject version 4 rather than silently dropping the association.

LiveVerso must update its compiler dependency and browser bundle together, route
captured instance commands through `compileSourceEntry`, and accept contract 4.
`sourceEntryAt?` and `SourceEntry.declarationName` are the source-resolution API;
`projectionRelationshipOf` exposes the typed association after browser validation.
Use the command's actual presentation snapshot, including scoped notation.
See `docs/HOST_INTEGRATION.md` for the call sequence. No LiveVerso, AnalysisDefs,
or upstream Verso source is changed by this work.

The historical Python TeX reference renderer does not support contract 4 or
editorial groups. Use the native Verso adapter for these plans; expanding the
historical renderer would duplicate shared composition logic.

## Verification

Initial milestone checks passed: **115 Node tests, 64 shared native/browser contract cases,
48 Chromium checks, and 37 architecture/fixture checks**, plus the Lean fixtures
below. Node and Chromium were rerun from the exact staged source, excluding
unrelated worktree edits and reusing the installed browser dependencies.

- `tests/compiler/ProjectionCoercion.lean`: direct and eta-expanded parents,
  conditional instances, generated and authored identities; computed, field,
  parameter/function target, composed-path and unregistered negative cases;
  explicit-presentation precedence, singleton/batch/reordered/repeated output,
  grouping policy, prose boundaries, source and occurrence preservation.
- `tests/compiler/ImplicitApplications.lean`: hidden implicit and proof arguments
  do not invent application syntax; explicit Unit application remains unchanged.
- `tests/presentation/CKNProjectionCoercion.lean`: the frozen real CKN command, complete
  parameter context, exact source and identities, and native decode round-trip.
  The test restores the source's local Data notation in its imported context.
- Existing core, declaration API, presentation context, passive source and
  instance-context tests pass. These exercise the affected shared boundaries.
- Browser tests use real KaTeX and Chromium: typed projection/structure/binder
  targets, mouse/keyboard activation, original source disclosure, and unchanged
  canonical packets. Public package types and imports pass external-consumer checks.
- Shared native/browser contract fixtures include a compiler-produced version-4
  packet, ordinary version-4 data, and malformed relationship cases. The fixture
  retains captured source and evidence; only its checkout path prefix is removed.
- The real CKN packet produces matching browser/native traces (seven events).
  Its PDF compiles with strict layout checks and is visually inspected alongside
  the browser output and an attached structure/relationship example.

Task-local packets, traces, screenshots, PDF and logs are in
`output/projection-coercion/`. These checks establish the feature's behavior;
they are not a new certification of every historical PDF or an end-to-end test
of an upgraded LiveVerso installation.

An independent Sol review identified two issues before completion: unsafe
constant-name access for non-constant target heads, and loss of named instance
identity in the literal path. Both were corrected with regression cases.
A final review also tightened the instance-source-kind and composable-component
invariants, with shared malformed-packet cases and a Lean fallback-composition test.
Credit for the underlying printing engine belongs to Kyle Miller's LeanTeX;
native TeX rendering uses Verso's existing public adapter boundary.
