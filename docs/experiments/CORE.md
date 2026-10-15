# Core architecture audit and executable result

Audit date: 2026-10-14. The source snapshot is the **dirty working tree** of
AnalysisDefs, not its last commit. No AnalysisDefs or LiveVerso sources were
modified by this task. The library-review skill's complete global rubric was
read; the inventory script was run against the initially empty LeanPrint repo.

## Evidence and decisions

The existing `LeanPrint.Export.expression` retains expression identity and delegates
mathematical typography to LeanTeX. `LeanPrint.Document.logicalTree` already makes
many semantic layout decisions centrally. These are valuable seams: PDF and live
HTML are real independent consumers. Starting from a new symbolic mathematics AST
would unnecessarily discard working rules for intervals, function spaces, finite
sums, dependent records, comparison chains, and constructor patterns.

The remaining duplication is concrete. `document.py:Document.tree` joins quantifier
introductions, manufactures `such that`/`satisfying`, groups adjacent lets and
contexts, and decides equation placement. LiveVerso's `leanprintLayout.ts` still
contains a schema-2 fallback that recognizes membership, relation constants,
typed bounds, and existential guards from operands. Its shared-tree path also
chooses prose independently. A shared logical tree is therefore necessary but
insufficient: a common display planner must own these choices as well.

`Registry.lean` contains two different kinds of machinery. Scoped attributes and
free-variable-keyed parameter names respect Lean identity. Process-global `IO.Ref`
callbacks for names, binding patterns, restrictions, sequences, and predicate
scopes were not a per-document profile mechanism. The separate profile-registry
implementation has since replaced all eleven callback authorities with typed
scoped environment hooks and captured profile snapshots; see
`docs/experiments/PROFILES.md` for its isolation and serialization checks.

`Source.lean` obtains canonical syntax ranges and original macro-stack syntax,
which is the correct source of literal provenance. The old command capture strips
the documentation modifier before collecting its visible source. Generated
`PrettyPrinter.ppExpr` text is separately useful, but must not be represented as
an exact author slice. The new model makes these categories distinct.

## Implemented module contracts

All three public core modules import Lean only (directly or transitively).

| Module | Responsibility | Public entry points |
| --- | --- | --- |
| `LeanPrint.Core.Model` | Typed evidence and document structure | `Formula`, `Binding`, `Logical`, `Field`, `Declaration`, `Block`, `Document` |
| `LeanPrint.Core.Plan` | Shared wording/grouping/display decisions and schema-3 output | `planLogical`, `planDeclaration`, `plan`, `PlannedDocument.toJson` |
| `LeanPrint.Core.Validate` | Scope and source-boundary checks | `validateFormula`, `validateBindings`, `validateLogical`, `validateFields`, `validate` |
| `LeanPrint.Core.Decode` | Strict chosen-plan interchange reader | `decodePlan`, `FromJson PlannedDocument`, `equivalentJson` |

`Formula` retains TeX as a practical common mathematical leaf. Its `leanFallback`
is explicitly generated Lean display. `source`, when present, is a literal UTF-8
slice with file, start byte, end byte, and exact text. `Origin` distinguishes
literal, elaborated, derived, legacy, and unknown evidence. `references` stores
binder identities, never display-name hashes. Arbitrary expression evidence is
retained separately in optional JSON; no backend needs to interpret it.
Navigation uses a separate `MathFragment` tree containing TeX text and explicit
`NavigationTarget` IDs. The compiler removes its own known navigation wrappers
once at ingress. Fragment text must concatenate exactly to the marker-free
formula TeX; nested targets and visually identical occurrences remain distinct.
Mixed equations preserve complete LHS/RHS `FormulaPart` values. A TeX LHS is
never concatenated into the generated Lean fallback string of its RHS.

`Binding.id` is a semantic local identity. An empty ID explicitly means a
display-only grouping; its original source records remain available. A field's
`id` is its document/projection identity, while `binderId` is its optional local
identity in the dependent record telescope. This distinction prevents a projection
name from accidentally being substituted for a free variable.

`Logical` preserves scope and branching. `Declaration` independently retains
definition LHS/body/presentation, contexts, original and grouped fields, inherited
parents, documentation, source evidence, pagination marker, and declaration-local
HTML macros. `Block` preserves ordered sections, inclusions, prose, formulas, and
literal source blocks. Macro environments must not be globally merged across
declarations, because a local override may cease to apply in the next section.

The planner selects scope labels, existential singular/plural and continuations,
context rows and labels, field captions, visible let bindings, and defining
equations. `displayBody` is the backend's selected body; `body`, `presentation`,
and `logicalEvidence` retain their independent evidence roles. A proof-valued let
is retained whenever supplied reference evidence shows a later use. TeX/browser
measurement may choose a compact versus expanded layout, but both alternatives
must display the same labels, conditions, and mathematical leaves.

The schema-3 wire format is deliberately explicit rather than Lean's default
inductive JSON encoding. Its logical `kind` is `formula`, `scope`, `let`, or
`group`. Ordered `blocks` coexist with a flattened `declarations` convenience
index. Backends should traverse blocks for document order, and never emit both.
Wire node keys combine document/inclusion occurrence path, declaration identity,
and structural path; repeated render requests keep a shared declaration identity
but different occurrence keys. Anonymous source entries can supply an explicit
`nodeKey`. These identify unchanged captured documents, without promising stability
across arbitrary edits. `sourceKind` retains the original
declaration/notation discriminator on literal reference entries. Legacy scope
imports set `inferContinuation := false` because their mathematical binding may
already contain the complete introduction (notably existential “such that”).

## Schema-3 metadata contract, version 1

Schema 3 now also requires `contractVersion: 1`. `sourceMetadata`, `coverage` and
`diagnostics` each carry their own `version: 1`; readers reject unsupported
versions. This is a declared boundary: an earlier unversioned schema-3 experiment
must be explicitly regenerated/migrated, not accepted by inventing semantic
defaults.

A declaration's `sourceMetadata.owner`, when known, records the actual
`moduleName`, optional declaration, and optional owner file. `availability` is
`available` only when an exact `SourceSpan` is present; otherwise it is
`unavailable` with an explicitly supplied cause, or `unknown` with a reason such
as “Source availability was not recorded.” An absent span alone never establishes
an owner, an imported file path, source capture failure, or permanent unavailability.

`Document.selections` is an optional pre-render inventory. Every entry has a unique
selection key, optional declaration identity, and intent to render or an explicit
unavailable/omitted disposition with a reason. Declaration identity, selection
identity, and document occurrence identity remain separate. An omitted selection
cannot simultaneously have an emitted occurrence.

The plan's coverage report contains:

- `selected`: the complete supplied selection inventory, if known;
- `rendered`: emitted declaration occurrences with no selected fallback display;
- `fallback`: emitted occurrences containing generated Lean fallback, including
  fallback operands inside mixed equations;
- `unavailable` and `omitted`: explicit pre-render dispositions, never inferred
  from missing blocks;
- `counts`: cardinalities of those arrays (`selected: null` when unknown);
- `selectionKnown` and `accountingComplete`: completeness of accounting, not a
  claim that every selection rendered successfully or that every backend ran.

For known complete accounting, selected count equals rendered + fallback +
unavailable + omitted counts. Each render-intended selection maps to exactly one
occurrence; repeated selections of the same declaration have separate keys.
Unknown selection inventories retain actual emitted/fallback counts, report
`accountingComplete: false`, and produce a `coverage.selection_unknown`
information diagnostic. Every fallback occurrence has a `presentation.fallback`
warning linked to its occurrence and, when recorded, selection. Incoming compiler
diagnostics are retained alongside these generated diagnostics. All diagnostics
have severity, stable code, message, and optional selection/occurrence keys.

`validateCoverage` checks the accounting contract; `validatePlannedDocument`
additionally checks that its report actually describes the selected displays,
that occurrence identities are unique, and that fallback diagnostics exist.
Unavailable source does not imply mathematical fallback: the mathematical
presentation can succeed while literal source remains unavailable.

`decodePlan` reads the chosen typed plan directly and checks the complete canonical
version-1 shape, duplicated inventories/metadata, counts, source ranges, lexical
references, and explicit flags. It does not invoke `plan`, strip unknown fields
silently, or reconstruct a missing `assumptions` flag. JSON object order is
irrelevant; array order remains significant. A regression changes a legal chosen
scope label and verifies decoding preserves it rather than replanning from the
original evidence. Pure tests also reject missing flags, forged counts, missing
source metadata, unsupported versions, lost selections, duplicated occurrences,
and unexplained missing-source metadata.

## Refactor map

- **G1 / P1 — central planning, implemented:** `Document.logicalTree`, Python
  `Document.tree`, TS `sharedTree/tree/context/definition` were separate policy
  owners. Move all semantic joining and labels into `Core.Plan`; consume planned
  fields in both backends. High reuse and bounded migration: bridge old logical
  JSON first, migrate both clients, then remove their old inference. Verify real
  PDF and live fixtures; passing core tests alone does not establish parity.
- **G2 / P1 — profiles, partially addressed by package separation:** generic
  `Mathematics` imports a substantial Mathlib surface; several profile modules
  import `AnalysisDefs.Analysis.*`. Keep Lean-only core, Mathlib profiles, and
  project-specific rules separate. Do not replace declaration identity checks
  with string matching to conceal those dependencies. Verify import closure and
  compile each package without downstream projects. The profile-registry slice
  now replaces global callbacks with typed scoped hooks and captured snapshots.
- **G3 / P1 — provenance, implemented data boundary:** distinguish literal syntax,
  generated Lean display, and rule-derived presentation. Capture original bytes
  before display-specific edits. Verify non-ASCII byte intervals and comments.
  The core validates byte lengths, not correspondence to a filesystem snapshot;
  capture-time validation belongs to the source adapter.
- **G4 / P1 — binder identity, implemented validation boundary:** shadowing,
  dependent records, and proof-valued lets cannot be handled by printed-name
  grouping. Validate lexical references and dependent telescope order. The
  strict bridge must populate identities that legacy grouped payloads omitted;
  absent reference metadata must remain a stated limitation, never a proof of
  closure.
- **G5 / P2 — notation registry:** retain scoped/local Lean attributes and
  declaration-owned templates that require every visible parameter. Split
  declaration notation, backend assets, and semantic expansion rules into typed
  registry entries eventually. The existing `View.kind` string dispatch is not
  an ideal final public API, but deleting it before rules migrate would harm
  output coverage. Test nested namespaces/sections and two receivers of the same
  record type before accepting replacements.

## Explicit do-not-refactor decisions

Do not replace working LeanTeX binding-power and two-dimensional grouping rules
with string concatenation. Do not identify mathematical concepts from TeX text.
Do not flatten all conjunctions, tuple trees, or equivalent statements without
preserving their original evidence. Do not expand named mathematical concepts
merely because their bodies are available. Do not treat an all-genres Verso
adapter as permission to copy or shadow Verso dispatchers. The core exposes
ordinary formula/document values; genre adaptation is a separate layer.

No Mathlib theorem replacement or upstream mathematical extraction is proposed:
this is metaprogramming/document infrastructure. Proof golfing and minimal
hypothesis changes are out of scope. No performance improvement is claimed
without measurement. Import isolation and shared planning are maintainability
changes, not evidence of faster elaboration.

## Executed checks and limits

Commands (from the new repository):

```sh
lake build LeanPrint.Core.Model LeanPrint.Core.Plan LeanPrint.Core.Validate LeanPrint.Core.Decode
lake env lean --run tests/Core.lean > experiments/core/sample-plan.json
```

Both passed on Lean `v4.35.0-rc2`, without importing Mathlib or building a dependency
tree. Tests independently specify shadowed names with different identities,
escaped sibling references, duplicate binder IDs, forward type references,
dependent field order, proof-let retention, UTF-8 source ranges, existential
wording, policy-defined context captions, defining equations inside lets, mixed
Lean/TeX equations, repeated declaration occurrences, repeated glyphs with distinct
navigation targets, nested references, and typed-document JSON round trips.
`sample-plan.json` is a runnable API sample, not
a golden-output assertion.

This is a complete typed core/planning slice, not by itself full legacy parity.
Remaining acceptance work belongs to the compiler bridge, retained mathematical
profiles, backend renderers, real document fixtures, and Verso/live integrations.
In particular, a legacy formula with no `references` cannot be proven scope-safe
by this validator; record locals must be supplied by the compiler. Dependent
types are checked by Lean during extraction, while the core validates identities
and ordering supplied by that trusted boundary.

## Final scoped-premise and partial-fallback repairs

`Logical.assumption` retains one canonical premise tree per proof binding. The planner emits `PlannedLogical.assumption` with the selected label, ordered premises, continuation and consequence. Each premise is validated before its proof binding enters the surrounding scope; variables quantified within a premise remain local to that premise. Consumers traverse these trees instead of rendering the binding's summary formula or moving quantifiers across an implication. Existing ordinary quantifier scopes retain their shape.

`MathFragment.fallback tex generatedLean` records a generated Lean snippet separately from its safe, compiler-produced TeX display. Fragment TeX composes inside the complete mathematical expression, including fractions and parentheses; consumers must not independently typeset incomplete fragment chunks. A whole-expression `leanFallback`, when available, remains preferred. No fragment concatenation is claimed to be a whole original Lean expression or literal source. Coverage recursively checks typed fragments, including equation operands and structured premises, without searching TeX for sentinel strings.

Native `lake build LeanPrint.Core.Decode` and `lake env lean --run tests/Core.lean` pass. Regression cases cover nested universal/existential premises, rejection of premise-binder escape and mismatched premise inventory, proof-binder availability in the consequence, partial fallback within a fraction, fallback coverage, and strict selected-plan JSON round trips. The sample generator itself decodes its final combined plan before writing `experiments/core/sample-plan.json`.

## Canonical wire contract version 2 (historical checkpoint)

Current producers emit version 3, adding selected field presentation and
declaration introduction records; readers still accept versions 1 and 2.
See [the planning contract](../EXTENDING.md#build-a-typed-presentation) and
[subsequent validation](../reviews/PDF_PRESENTATION.md). This section retains
the original serialization experiment and its measurements.

The full Navier export measured 700,015,616 bytes in compact version 1. Its `blocks` occupied 349,877,081 bytes and its duplicate top-level `declarations` index another 349,840,806 bytes. Values of generated `nodeKey` strings alone occupied 135,731,984 bytes, largely because every nested TeX fragment received a repeated absolute path. This exceeded Node's maximum single-string size before rendering began.

Version 2 keeps `schema: 3` and emits `contractVersion: 2`, `title`, `assets`, `coverage`, `diagnostics`, and authoritative ordered `blocks`. It omits the duplicate top-level declaration array. Consumers derive an ordered array of references by traversing declaration blocks through sections/inclusions; this makes no mathematical display decisions. All typed originals, raw migration evidence, source spans, diagnostics and coverage remain present. Logical/formula node keys and equation operand keys remain; mathematical fragments retain their semantic target IDs and occurrence metadata without redundant path keys.

`decodePlan` supports versions 1 and 2. The version-1 reader reconstructs the original canonical duplicate index and fragment keys and checks the entire input for consistency; it does not silently ignore a contradictory index. Version 2 requires blocks and rejects an unexpected duplicate index. Tests verify both round trips, missing blocks, conflicting indexes, unsupported versions, unchanged navigation targets, and preserved equation operand keys. New output uses only version 2.

A read-only exact structural projection of the existing Navier version-1 JSON to this representation measured 282,549,262 bytes (269.46 MiB), a 60% reduction. This is a projection measurement; fresh Lean version-2 conversion and full rendering remain the authoritative integration checks.

The remaining evidence tree is still large. A future normalized evidence archive could reduce repeated raw expression subtrees, but is separate from this bounded serialization fix; no provenance was removed to make the target fit.

Quantifier introduction preserves `Binding.display` for every binding category,
including proposition-valued witnesses subsequently used by dependent expressions.
A private presentation-role choice distinguishes introductions from assumptions;
it does not change the wire `role` classification (`hypothesis`/`parameter`) or
factual `isProp`. Context and assumption policy still select proposition types.
`tests/review/ProofWitnessScope.lean` exercises actual selection, export, bridge,
validation, planning and canonical decoding with a named smoothness proof used via
`hc.of_le`; negative controls reject the old type-only display and a missing binder.
