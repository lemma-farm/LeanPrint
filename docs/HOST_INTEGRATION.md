# Integrating an independent host

LeanPrint, LiveVerso, and the future visual-paper plugin are separate packages.
Both hosts depend on LeanPrint; LeanPrint does not import either host. They may
also use Verso directly. The optional LeanPrint Verso adapter depends on Verso
through its public APIs, without upstream patches.

## Responsibilities

| Owner | Responsibilities |
| --- | --- |
| LeanPrint | Lean extraction, notation/profile capture, binding identity, source provenance, mathematical planning, validated presentation contract |
| LeanPrint browser component | Project a validated plan, expose references, mount/update one occurrence |
| Optional Verso adapters | Project the shared mathematics into the host genre or native TeX |
| LiveVerso | LSP/RPC sessions, command snapshots, cancellation, caching, document revisions, editor positions, container lifetime and view state |
| Visual-paper plugin | Narrative structure, figures, graph interactions, reader panels and navigation destinations |
| PDF example | Article template, fonts, page geometry, file IO and LuaLaTeX invocation |

Ordinary document structure belongs to Verso or the host. A host must not
reconstruct mathematical meaning, references, or source ranges from rendered
TeX. TeX leaves and structured reference fragments remain the deliberate math
boundary; no new complete mathematical expression language is required.

## Compile one declaration in Lean

Import `LeanPrint.Compiler`. In an existing `TermElabM` context:

```lean
let result ← LeanPrint.Compiler.compileDeclaration {
  name := resolvedName
  occurrenceId := "editor/main-statement"
  title := some "Main statement" }
let plannedDeclaration := result.declaration
let packet : Lean.Json := result.toJson
```

Presentation context is independent of this output selection. Capture the
document's recognized vocabulary explicitly and reuse it when emitting subsets:

```lean
let presentation ← LeanPrint.Compiler.capturePresentationContext
  #[``plainValue, ``usesValue]
let result ← LeanPrint.Compiler.compileDeclaration
  { name := ``usesValue, occurrenceId := "editor/main-statement" }
  (context := some presentation)
```

The same context yields the same notation, references and fallback status for
singleton, batch, reordered and repeated requests. Omitting `context` captures
the current environment/options with no additional vocabulary: selecting a
definition does not implicitly expose it to the printer. This corrects the
selection-dependent behavior in `de3bbd8`.

A context freezes the Lean environment, options and presentation registries,
including scoped notation. All requested names must already exist in that
environment; capture a new context when declarations or relevant dependencies
change. Use `capturePresentationContextFrom environment options vocabulary` at
an existing host snapshot. For documents with different authored notation
scopes, retain the appropriate context per occurrence while supplying the same
document vocabulary. The legacy batch exporter still preserves each entry's
captured scope and explicitly supplies its full inventory as vocabulary. It
also applies a separately captured final global document style, so a later
global annotation can affect a paper without mutating an earlier incremental
request. Hosts using that legacy API can supply the same
`DocumentPresentationContext` to singleton and batch selections.

Resolve `resolvedName : Lean.Name` with Lean at the host's actual elaboration
snapshot. The result contains a typed `Compilation` (`document`, `planned`) and
the selected `PlannedDeclaration`. `toJson` emits the existing canonical schema
3, contract version 3 (version 4 for projection relationships, or 6 for
comprehension scopes and authored parent receiver aliases), with exactly one
top-level declaration block. It does not
require registering `#render`, compiling the whole document, writing a file, or
starting another Lean process. Existing tagged declarations do not leak into
this explicit selection.

### Source commands and underlying structures

Use the shared source capture to resolve an anonymous instance; do not reproduce
Lean's generated-name convention in an editor:

```lean
let some source := LeanPrint.sourceEntryAt? snapshotEnv file sourceStartByte
  | throwError "No captured source command"
let result ← LeanPrint.Compiler.compileSourceEntry source "editor/command-42"
  (context := some presentation)
```

`SourceEntry.declarationName` is the kernel identity, including generated
instance names. `SourceEntry.name` keeps the historical authored-name identity.

`SourceEntry.rendersTransparently` records an explicit
`@[renders_transparently]` notation annotation. Such a command remains available
for source inspection, but introduces no separate mathematical document item or
display rule. A host composing a mathematical view command by command should
omit notation entries with this flag before calling `compileSourceEntry`.
Expressions using the notation still compile normally in their captured Lean
context, with existing mathematical notation and references preserved. Do not
filter by source text or hide the definitions those expressions refer to.
An explicit `compileSourceEntry` request continues to return the literal source
entry, including for a transparent notation; it is the source-inspection API.

The lookup uses the captured `SourceEntry.offset`; doc comments are retained
separately, so their start is not necessarily the captured source's start.
`compileSourceEntry` recognizes registered `Coe`/`CoeOut` instances whose map is
definitionally equal to a direct parent-structure projection. It presents
`data : S → D`, keeps all parameters/assumptions, and retains the instance's exact
source and original definition. Other instances keep the literal source view.
Call at the command's captured environment so scoped instances remain available.
An explicit `Definition.presentation` takes precedence over the automatic map
view. Recognition does not overwrite authored mathematical presentation.

For a whole source file, call `Compiler.compileSourceDocument contexts title`
in `CommandElabM`, passing `PresentationContext` values captured after successive
commands. It preserves authored curation, sections, notes and notation snapshots;
otherwise it includes local source declarations, excluding registered LeanPrint
presentation callbacks and explicitly transparent notation commands from
automatic selection. Explicit selections remain
authoritative. Unsupported presentations
retain literal Lean source and diagnostics. The PDF CLI uses this same API.
Hosts keep ownership of frontend execution, scheduling and file IO.

The typed `Core.Declaration.relationship` records the owner, parent, projection,
coercion family, and three mathematical parts. In the browser, after normal plan
validation, `projectionRelationshipOf(declaration)` exposes that association.
Navigation continues to use ordinary typed formula references: the map points
to the actual projection, and the host supplies the destination/callback.

Shared planning attaches a relationship immediately following its owner using
`PlannedBlock.attachedDeclarations`: one complete owner and an array of
`PlannedAttachment` values, each with a caption and complete declaration.
This is distinct from an editorial group of peers. Renderers give the owner one
main heading and number, with a flush-left “Coercions” subsection
(or its authored title). Both selection identities, sources, contexts and coverage
entries remain intact. Occurrence keys are assigned before attachment, so changing
the composition policy does not change those identities. Parameters are not hidden
by matching printed names: owner and instance can have distinct binding identities
or additional hypotheses.

Planning never moves a declaration across prose, sections, inclusions, or an
authored group. Set `attachProjectionRelationships := false` in `Core.Policy` for
separate blocks. Composed objects use contract **5**; an individually compiled
instance remains a complete contract-4 one-block plan. Use `mountLeanPrint` for a
composed object packet; `mountDeclaration` continues to accept exactly one
declaration. LiveVerso may instead mount an independently compiled instance in a
host-owned subsection using `relationship.owner`, without recompiling the whole
document. Repeated owner occurrences must be resolved by the host's occurrence
IDs, not by choosing an arbitrary matching Lean name.

LiveVerso migration: its current anonymous-command branch builds a literal plan
directly. Route captured instance commands through `compileSourceEntry`, and update
the browser bundle/accepted contract versions to include **4, 5 and 6**. This repository
does not modify LiveVerso or upstream Verso. Hosts may offer a source-only view
using the retained source; LeanPrint never silently discards instance occurrences.

Structure presentation refers to each parent by its type and component tuple.
An authored receiver alias is carried as `Parent.receiver` and displayed as
“Extends Data as data”. It refers to the actual inherited constructor field.
The alias is optional; absent aliases serialize no receiver key. Contract 6
requires matching display/evidence formulas and validates their binder references.
Inherited fields are named in the “with old fields” tuple and are not expanded
by default. The child's own fields follow under “New fields”, using the same
field renderer as a structure without parents. Select `fieldDescriptions := .display` to show each field as “name: description”, followed by its mathematical
content; `.preferDescription` deliberately omits names when prose is available.
The full inherited telescope stays in source evidence, including the binder identities used by dependent presentations.
An explicitly self-contained document can opt into `expandInheritedFields := true`
in `Core.Policy`. This is a shared planning choice used by every adapter; the
default PDF and browser styles do not draw a shaded inheritance table. Recompile
stored packets to use the new default; old expanded plans retain their selection.

This first version intentionally does not describe arbitrary computational
coercions, ordinary record fields, coercions to functions/sorts, or composite
inheritance paths as underlying structures. No injectivity/inclusion is inferred.
See [the implementation review](reviews/PROJECTION_RELATIONSHIPS.md).

For several explicit requests use `compileDeclarations requests title`. Repeated
Lean names are allowed with distinct, nonempty `occurrenceId`s. The compiler
preserves request order and records the host identity as `selectionKey`.
`Compilation.declaration? occurrenceId` retrieves the corresponding typed result.
For per-container mounting, request one declaration per packet; a multi-block
document is for a document host, not accepted by `mountDeclaration`.

Use `capture requests title` or
`captureFrom environment options requests title` when capture and execution are
separated. Later, call `compile snapshot` in `TermElabM`. The snapshot preserves
the environment, options, selected printer/profile registrations, annotations
and source inventory. It is trusted, in-process data: obtain it through these
constructors and do not serialize it as an RPC/session protocol. Lean local
contexts, metavariables, server request lifetimes and error handling remain the
host's responsibility. Only supported named definitions, theorems and structures
are accepted; this is not an arbitrary open-expression or tactic-goal API.

The capture and compile convenience functions accept a final optional `context`
argument. An explicit context supplies the environment/options, even if the
caller's current elaboration state has advanced. `extractDocument snapshot`
exposes the typed extraction stage for instrumentation or core clients;
`compileDocument` must still validate and plan it before rendering.

`compileDocument` accepts a typed `Core.Document` and runs the same validation,
planning and complete-selection accounting as batch export. Supply an explicit
selection inventory when constructing such a document; unknown selection
coverage is not accepted as a successful compilation. Advanced core clients can
still use `Core.plan` with their own explicitly documented coverage policy.

Shared editorial selection also belongs to LeanPrint. The plan records selected
field captions/descriptions and declaration introductions; LiveVerso and PDF
consume the same selections. A host can pass `Core.Policy` while compiling,
including `fieldDescriptions := .display` when source field prose is wanted.
It should not suppress repeated-looking text or reconstruct introductions from
the raw evidence in its renderer. Host composition still owns narrative order,
panels and surrounding document structure; physical layout belongs to the
appropriate adapter. See [the planning contract](EXTENDING.md#build-a-typed-presentation)
for v3 editorial selection, v6 semantic scope/receiver data and strict backward-reader behavior.

The proven extractor still uses the historical JSON bridge internally. This is
an implementation detail behind the typed API, not a payload the host should
inspect or depend on. Direct typed extraction can replace it incrementally.

## Mount and update one occurrence

Build the browser package with `npm ci --prefix web` followed by
`npm run --prefix web build`. The build produces importable ESM entries,
standalone TypeScript declarations for ordinary consumer configurations,
and the existing `LeanPrintRuntime` IIFE for Verso asset registration. No new
runtime dependencies were added. TypeScript is a pinned build-only dependency
for generating declarations; esbuild remains the browser bundler. The package remains private; consume a pinned
checkout/local package rather than assuming it is published on npm.

```ts
import {mountDeclaration} from '@leanprint/render/mount';

const mounted = mountDeclaration(container, {
  occurrenceId: 'editor/main-statement',
  revision: hostRevision,
  plan: packet,
}, {
  resolveLink: (target, context) => destinations.href(target, context),
  onPreview: (target, context) => previews.show(target, context),
  onActivate: (target, context) => navigation.open(target, context),
});

// Only after the host checks that this asynchronous result is still current:
mounted.update({
  occurrenceId: 'editor/main-statement',
  revision: nextRevision,
  plan: nextPacket,
});
// When the host removes this occurrence:
mounted.dispose();
```

The IIFE exposes the same function as `window.LeanPrintRuntime.mountDeclaration`.
Use one host-owned container per occurrence. Updating another container leaves
this one's DOM, disclosure state, focus and selection untouched. An equal
revision is a DOM no-op, after validation; the host promises that equal revisions
mean equal presentation and binding context. A changed revision replaces this
occurrence's subtree. State restoration within that changed subtree is a host
policy, not a promise that all focus and scroll positions survive every edit.
Invalid packets and invalid identity changes throw before replacing valid
content. Disposed or superseded handles cannot update a newer mount.

Each public rendering operation validates its input once and passes the checked
result through its synchronous internal pipeline. Equal-revision updates still
validate once before returning, including objects previously seen by the mount;
mutable object identity is never a validation cache. Hosts can avoid calling
`update` when they already know no new result needs delivery.

`@leanprint/render` is the pure renderer/decoder entry and does not import KaTeX,
the DOM mount, Node processes, or an editor scheduler. It exposes `renderPlan`,
`decodePlan`, `validatePlan`, and `declarationsOf`. Supply the math renderer to
`renderPlan`. `@leanprint/render/navigation` provides delegated browser actions
for hosts that assemble the rendered HTML themselves. The optional `mount`
entry bundles the pinned KaTeX runtime and fonts. Preserve its license banner.

## Identity and navigation

Keep these identities separate:

* A Lean declaration name or compiler binding ID identifies a mathematical
  target. A local binder ID is scoped evidence, not a source position or a
  cross-edit identity.
* A host `occurrenceId` identifies a particular inclusion or panel. Allocate it
  from the host's document model; inserting a preceding paragraph should not
  rename every later panel. Two inclusions of the same lemma get distinct IDs.
* A host revision identifies that occurrence's presentation and interaction
  context. Change it when relevant dependencies or bindings change, even if the
  visible TeX looks the same.
* The plan's `occurrenceKey`, formula `nodeKey`, and fragment ordinal describe
  addresses within that plan. They are not guaranteed stable across arbitrary
  edits and must not replace host identities.

Navigation callbacks receive the compiler's target and semantic context, plus
`hostOccurrenceId` and `hostRevision`. `onActivate` may open a Lean definition in
the editor, show a reader panel, or coordinate a diagram. `resolveLink` may supply
a normal safe URL. The renderer invents no destination. Source navigation must
use the host's actual source maps; it must not infer a location from TeX or an
FVar name. Rendering the same packet in two hosts does not create shared global
navigation state.

## LiveVerso migration sequence

1. Pin a tested LeanPrint revision compatible with the host's Lean toolchain.
   Add its optional mathematical profile only where needed.
2. Retain the persistent Lean worker, command snapshots, request cancellation,
   import/dependency invalidation and editor URI mapping. Invoke the declaration
   compiler from the existing RPC at the chosen snapshot.
3. Return the canonical packet plus the host's session/version/occurrence data.
   Check freshness before displaying it. Do not put LeanPrint in charge of a
   second session or competing request queue. `web/live.ts` and
   `web/lean-compiler.ts` remain optional reference adapters, not required imports.
4. Replace the old mathematical renderer with one `mountDeclaration` per host
   occurrence. Connect preview/activation/link callbacks to host services.
5. Test edits to statements, notation, profiles, imports and dependencies;
   cancellation; repeated inclusions; source navigation; and unchanged view state.
   Compare warm selected-declaration latency against the current LiveVerso on
   the same machine before cutting over.

Do not key a semantic cache only by declaration name or source text. Its
validity also depends on the actual elaboration/dependency snapshot, activated
presentation registries, options and toolchain. The host already owns this state.
Include the explicit presentation vocabulary and its captured scope in this
invalidation policy.

## Compose independent TeX fragments

Use `LeanPrintVerso.TeXBody.renderWithTrace planned options`. The host supplies
`options.anchorNamespace`, `declarationOffset`, `headingOffset` and `sectionOffset`; all have
legacy-compatible defaults. For independent fragments, use a nonempty namespace
and unique host occurrence IDs. The namespace and identity are encoded safely
as separate components. A selection identity is preferred; structural occurrence
keys are used only when a block has no selection identity. In that case, use
distinct namespaces for independent plans whose structural keys may coincide.

```lean
let left ← TeXBody.renderWithTrace leftPlan { anchorNamespace := "article" }
let right ← TeXBody.renderWithTrace rightPlan {
  anchorNamespace := "article"
  declarationOffset := left.nextDeclarationOffset
  headingOffset := some left.nextHeadingOffset
  sectionOffset := left.nextSectionOffset }
```

Here `leftPlan` and `rightPlan` use distinct selection IDs such as `article/left`
and `article/right`. Alternatively, assign each inclusion its own namespace.
The host must ensure the resolved anchors are unique across the composed
document; the renderer rejects duplicate resolved anchors within one operation.
Declaration offsets count all emitted declarations, including attachments;
heading offsets count primary numbered items. Pass both continuation offsets
when composing fragments containing attachments. Omitted `headingOffset`
defaults to `declarationOffset`, preserving behavior for older hosts without
attachments. Section offsets count sections. A positive declaration offset also means a first
declaration marked `newPage` honors that page break.

`declarationLabel` and `declarationEndLabel` resolve the exact labels for a
planned declaration with the same options. Namespaced rendering establishes
distinct hyperref destinations when `\phantomsection` is available. These
helpers support host hyperlinks and page references; numeric `\ref` values are
still the host template's responsibility. Semantic term-level PDF navigation
is not implemented. The article and compatibility wrappers accept the same
options; the empty namespace retains the existing whole-document output.

### Theorem bodies inside host paragraphs

`TeXBody.renderWithTrace` also returns `statements`, one `StatementFragment` per
theorem occurrence. Each fragment has its `occurrenceKey`, a complete `block`,
and optional `paragraph` and `continuedParagraph` alternatives. These are the
checked theorem body, not its title or surrounding parameter context; the host
must retain that context when composing a larger explanation.

Pass `{wrapRows := true}` to allow a complete linear quantifier chain, atomic
conjunction, or binary equivalence to read as a paragraph. Use `paragraph` at the
start of a sentence and `continuedParagraph` after a host connective when its
leading quantifier should be lowercase. Structured assumptions, local lets,
fields and branching conditions retain their block presentation. If an optional
alternative is absent, use `block`; do not flatten its mathematical structure.

The alternatives are native measured `Verso.Output.TeX` values and require
`TeXBody.defaultStyle`. They wrap short content and fall back to the block when
tall mathematical content requires it. They reuse the original traversal and
occurrence trace; a host does not need to compile or traverse the statement
again. This API is specific to native TeX composition and adds no browser or
core wire-contract requirement.

## Scope and remaining work

The handoff establishes usable declaration compilation and display boundaries;
it does not claim that LiveVerso has been migrated or benchmarked. The schema-3
packet still retains audit evidence and duplication for native compatibility.
Selecting one declaration avoids transporting the full publication document.
For browser display, import `LeanPrint.Core.Presentation` and call
`result.planned.presentationJson`. This validates the canonical plan first and
produces the separate, versioned `leanprint-presentation` packet accepted by the
shared browser renderer. It removes duplicated audit structures while retaining
rendering data and binding identities. Keep the canonical plan for verification
and native PDF rendering: a display packet is not accepted as canonical input.
See the [browser contract](../web/README.md) for its limits and strict decoder.
The full-document Navier benchmark is not an editor latency claim.

The [large-declaration phase measurements](reviews/DECLARATION_PERFORMANCE.md)
separate extraction, planning, serialization, decoding, KaTeX and DOM costs.
They show that extraction remains the largest measured cost, and individual
packets still reach 4.35 MB. LiveVerso integration must measure its own worker,
transport and invalidation behavior before setting an editor latency target.

PDF remains supported through the optional Verso adapter. See
[the PDF example](../examples/pdf/README.md) for the distinction between reusable
TeX projection and the sample article host, and [validation](VALIDATION.md) for
the checks actually performed.
