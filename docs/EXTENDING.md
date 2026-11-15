# Extending LeanPrint

This guide describes interfaces present in the repository, including the explicitly transitional inherited layer. Production export and native Verso TeX generation are implemented in Lean; Python consumers are optional reference/test tools. [Validation status](VALIDATION.md) records the observed coverage of the native path. The root `LeanPrint.lean` imports the typed core only. Importing it does not automatically install mathematical rules, export commands or a Verso genre.

## Build a typed presentation

`LeanPrint.Core.Model` defines the output-independent model:

- `Formula` carries TeX, optional generated Lean fallback, `Origin`, binder references, optional exact `SourceSpan`, display intent and optional evidence. `MathFragment` records text, references, generated fallback and ownership-stop groups; `NavigationTarget` carries an encoded target ID, optional declaration, actual local `bindingId` when applicable, and printer occurrence evidence. Semantic identity may repeat; occurrence and formula context identify a particular use. `FormulaPart` and `EquationParts` keep a mathematical left side and generated Lean right side separate rather than labeling TeX as Lean source.
- `Binding` keeps its identity separate from source/display names, type, optional value and grouped source evidence.
- `Logical` has formula, scope, assumption, let-binding and group constructors. An assumption retains proof-binding identity separately from its recursively planned premises; display each premise once, rather than also printing the binding type as a summary. `ScopeHeader` distinguishes universal, existential, comprehension, assumption and custom scopes. Comprehensions introduce elements satisfying a predicate; the shared planner supplies “such that” and joins a following condition heading. Scope meaning comes from `kind`, never its visible label. `GroupRole` distinguishes sequence, alternatives and equivalence. Quantified introductions retain authored witness names even for proposition-valued binders; factual `isProp` metadata alone does not determine assumption-style display.
- `Declaration` retains context, body, original fields, optional `fieldPresentation`, parent records, source, declaration-local `htmlMacros`, source owner/absence metadata and optional notation preview. Selection identity, semantic declaration identity and planned `occurrenceKey` serve different purposes; repeated `#render` occurrences need distinct output anchors. `Field.binderId` is the dependent record-telescope identity, distinct from its projection/declaration `id`. A grouped field is a presentation alternative, not permission to delete the original fields.
- `Block` supports declarations, prose, formulas, literal source, nested sections and inclusions. `Document` adds ordered blocks and assets.

`SourceSpan` uses UTF-8 byte offsets and exact text. `Origin.literal` means actual source; `Origin.elaborated` means generated display; `.derived` records a rule and sources; `.legacy` explicitly marks inherited evidence. A `leanFallback` is not an exact-source claim. An adapter must not fabricate spans from pretty-printed expressions.

Pass a `Document` to `LeanPrint.Core.plan` from `Core.Plan`. The optional `Policy` supplies shared labels such as “For every” and “Parameters”. `planLogical` and `planDeclaration` are available for smaller units. Planning retains the original declarations in `PlannedDeclaration.original` and serialized `logicalEvidence`. `PlannedDocument` serializes as schema 3, choosing contract version 3 for ordinary plans, 4 for projection relationships, 5 for attached declarations, and 6 when comprehension evidence or a parent receiver alias is present. Nested sections and attachments propagate the required version. Declarations appear only inside ordered `blocks`; `web/plan.ts` derives a reference-preserving index without duplicating or replanning them. Readers also accept legacy versions 1 and 2. Version 1 contains a flat index and is accepted only when it agrees with the blocks. No version permits replacing sections, inclusions or prose with a flat list.

Version 6 adds `ScopeKind.comprehension` and optional `Parent.receiver : Option Formula`. The receiver is the authored alias of the actual inherited constructor field, so a parent can display “Extends Data as data”. Its references must resolve in the original record telescope; inherited component fields do not introduce a replacement identity. Display and retained evidence must agree. An absent receiver is omitted from both JSON objects, including in v6; serializers for v1–5 always omit it. The Lean and browser decoders remain strict: earlier versions reject the new scope kind and any receiver key, including `null`. Upgrade both consumers before sending v6 packets.

Version 3 makes editorial choices explicit. Each `PlannedField.presentation` contains a caption and selected description; `PlannedDeclaration.introduction` contains an optional signature, optional lead formula and label. Adapters render these records rather than independently selecting from raw metadata. By default, field descriptions remain source evidence (`Policy.fieldDescriptions := .sourceOnly`); use `.display` while planning to show them alongside field names, or `.preferDescription` to use authored prose as the introduction and fall back to a field name when prose is absent. Hosts select this policy before planning, using the shared `Policy.fromPartialJson` decoder. No text matching is used to guess which descriptions are redundant.

Descriptions explain the mathematical body; they never replace it. Every field
keeps its Lean-derived condition under all three description policies.
Prose-like notation must be accompanied by its defining mathematics in the
document, just like a symbolic abbreviation.

A definition's supplied presentation takes precedence over its raw defining equation, including for non-proposition definitions. `Declaration.signature` opts into a notation row: definitions use `Definition.lhs` for that row, while other declarations use the supplied signature. When the signature is absent, the mathematical body still appears without a notation row. A distinct original signature is retained as metadata, not displayed a second time. The raw body, source docs and evidence remain available. This is a documented selection rule, not a claim that two different formulas are equivalent.

Historical packets retain their original editorial choices: v1/v2 readers display their original signature, field docs, and the definition LHS when their definition label requests it. They do not apply today's planner to old packets. Recompile from source to obtain the new defaults. All versions use `/introduction/signature` and `/introduction/lead` in traversal traces. Upgrade native and browser consumers together before emitting v3 packets.

`LeanPrint.Core.Validate` checks source-span byte lengths, supplied reference scope, dependent binding/field order and duplicate identities. The checks validate supplied evidence: an empty reference list from a lossy legacy input does not establish that the formula is closed. `validate` checks a `Document`; validate again at trust boundaries rather than assuming JSON shape alone guarantees fidelity.

Planning emits structural hints such as `compactBody`, `joinNextScope` and `inlineCandidate`; it does not measure browser or TeX width. Consumers decide physical placement without changing scope, assumptions, original field coverage or mathematical notation.

`joinNextScope` offers two adjacent universal or existential introductions as a flowing header, including alternation, when together they introduce at most four bindings and end at a formula or sequence. Each quantifier, binding and dependency stays in its original scope. Assumptions, local definitions, alternatives and longer chains keep their boundaries; renderers also split an eligible header when its measured width requires it.

These data types are an evidence-carrying interface, not a proof that arbitrary TeX means the same thing as a Lean term. Check invariants where data enters the model, and test backend preservation independently.

## Register mathematical presentation

The inherited author API is implemented in `LeanPrint.Registry` and `LeanPrint.Notation`:

```lean
@[tex_name r"F" names := (x := "t")]
def displayExample (x : Nat) : Nat := x

@[tex_notation r"G(@x@)"]
def templateExample (x : Nat) : Nat := x
```

`tex_name` changes a declaration's mathematical name. Optional `names := (...)` entries name actual declaration parameters; they are resolved to local-variable identities, so a nested binder with the same spelling does not inherit the alias.

`tex_notation` names template operands by Lean parameter name. Every explicit non-proof parameter must occur; an implicit non-proof parameter may also be requested explicitly by name. Instance dictionaries and proof parameters cannot be selected. Unknown or omitted explicit operands are rejected, and overapplication cannot disappear behind a template. `(prec := n)` sets expression precedence (default 1024). Argument occurrence validation does not prove the template's mathematical meaning or prevent malicious TeX from concealing content; notation remains trusted presentation code.

`attribute [local tex_name ...]` and `attribute [scoped tex_name ...]` use ordinary Lean attribute scopes for imported declarations. Global declaration-owned attributes belong at the original declaration. `tex_field_name` applies only to a structure projection and names a bound schema component; it is distinct from projection notation, which must retain the record receiver. Its string must be nonempty and have no template slots.

`tex_expand` explicitly displays a definition's actual body. It also accepts
`Prop` structures whose constructor fields are independent propositions: their
instantiated field types become a conjunction, preserving quantifiers and
parameter identities. Empty structures display `True`, and a single field
displays its proposition. This is logical equivalence to constructor conditions,
not definitional unfolding of an inductive type. Data-bearing or dependent
structures are rejected; their fields cannot be dropped to manufacture a
conjunction. Partial applications stay unexpanded. The declaration's own
signature remains symbolic, and an explicit expansion takes precedence over
shorthand notation in uses. Original source and expansion origin remain evidence.

For native Lean notation, import `LeanPrint.Notation`. When the notation only
makes Lean convenient to write, attach `renders_transparently`:

```lean
@[tex_notation r"E(@u@,@r@)"]
def energy (u r : Nat) : Nat := u * r

@[renders_transparently]
local notation "𝓔" => energy
```

This introduces no display rule: expressions using `𝓔` render through the
existing presentation of `energy`, including its arguments. It does not unfold
the definition at every use. The whole-file mathematical document includes the
definition but no separate numbered notation command. Exact notation source
remains available in reference exports and explicit source-command requests.
The same annotation works on composite notation and native infix/prefix/postfix
commands; Lean still controls elaboration, precedence and scope.

Use `renders_as` when introducing an actual display spelling:

```lean
@[renders_as r"\ensuremath{\mathbb N}"]
local notation "NatDisplay" => Nat
```

Templates with operands use `#1`, `#2`, etc. in notation operand order, not expanded constant argument order. Each operand must occur. `(priority := n)` controls matching priority (default 1000); larger values win, and the most recently activated rule wins ties. The registry is scoped. The RHS is elaborated to a typed pattern, and each attempted match uses isolated metavariable state. Equivalent expressions can match the notation even when the author used another spelling: typed matching is not source-spelling recovery.

`renders_as` and `renders_transparently` are mutually exclusive. Unannotated
notation keeps its existing behavior; transparency is an explicit author choice.
When introducing a new mathematical shorthand, include its defining mathematics
in the exposition. `renders_as` currently registers the display rule and retains
the source command; it does not automatically synthesize a mathematical notation
introduction.

For custom low-level rules, the inherited machinery exposes `LeanTeX.latexPP` and the LeanTeX rule syntax. `LeanPrint.textOf` returns compositional `LeanTeX.Tex`; use `atomTex`/`rowTex` and typed concatenation to preserve references and fallback evidence. Projecting an operand through `.plain` before composing output destroys that evidence. Flat `atom`/`row` remain suitable for newly authored literal TeX. The current exporter converts typed `Tex` directly into `MathFragment`; the legacy marker decoder is only a historical ingress adapter. The central printer retains noncompatible hidden dictionaries as typed generated-source qualifiers after dispatch, including prefix paths. Profiles that turn a concrete carrier operation into familiar notation must check a typed canonical witness rather than treating current instance synthesis or import provenance as proof of compatibility. The Real/Complex norm and Real scalar inner-product rules illustrate this distinction. Keep general mathematics in its profile and paper names outside generic extraction. Inspect existing profile rules and their negative tests before registering a new one.

The Mathlib profile's defining-root presentations explain Euclidean-space
aliases, show snowflaking as a pointwise power of the carrier's distance when
that distance exists, and retain a homeomorphism's source and target alongside
its actual defining map. These views leave nested notation compact and respect
authored notation. They do not identify homeomorphic spaces as metric spaces or
remove a measure's pushforward. A paper can name its coordinate identification
and group it with the transported measure using `#render_group`; CKN demonstrates
this without a document-specific printer rule.

Use `tex!` when interpolating existing `Tex` or `LatexData` operands: its `ToTex` conversion preserves child references and fallback nodes. `LatexData.render` returns structured `Tex`; `.latex` and `Tex.plain` are terminal string projections. There is no `ToString Tex` instance. `runLatexPP` returns structured data; `run_latexPP` is the legacy text-only entry point. Check `Tex.hasFallback` or `fallbackSources`, never sentinel command spelling.

The Mathlib average printer shares the ordinary integral's binder, domain,
measure and differential handling, with `\fint` as its operator. Finite averages
use a crossed sum. The supplied native macros need no extra font package and
respect an existing host definition of `\fint`; browser assets provide the
corresponding KaTeX operators. Extended-real exponentials render as exponentials,
and injective real/nonnegative-real inclusions may be implicit. A `toReal`
conversion of an unknown or infinite value remains explicit. Removing such a
conversion belongs in a justified mathematical reformulation of the source,
with finite-case equivalence and an infinity counterexample when applicable.

Typed profile hooks now live in `LeanPrint.Hooks`, using persistent scoped environment extensions instead of process-wide callback references. A `Hook α` registers checked declaration names and priorities; `Hook.get` selects the highest-precedence value, `getAll` supports explicitly composed partial rules, and `snapshot`/`restore` retain activation evidence. Callback implementations remain Lean declarations; closures are not serialized. Registration happens through the attribute associated with the hook (for example `@[print_binder_group]`), with ordinary local/scoped attribute behavior.

Hook priority defaults to 1000; higher priority wins, then the most recently activated registration. `Hook.get` chooses one callback and does not try another when that callback returns `none`; consumers that compose partial rules must use `getAll` explicitly. For example, `attribute [local print_binding 2000] myBinding` overrides within its Lean scope. Hook attribute erasure is unsupported; use local or scoped registrations for temporary overrides.

`PredicateScope` supplies `predicate`, `label`, `binderSuffix` and `kind : Core.ScopeKind := .custom` through `print_predicate_scope` or `print_definition_scope`. A set-comprehension callback supplies `.comprehension`; a universal predicate can supply `.universal`. The exporter carries this semantic kind into shared planning, which selects connective wording without recognizing labels or parsing TeX. Archived already-composed logical inputs retain their recorded continuation choices.

`@[print_definition_presentation]` registers a `DefinitionPresentationCallback`
(`Expr → LatexPrinterM (Option LatexData)`) for the complete defining right-hand
side after its parameter telescope is opened. It does not affect recursive
printing inside other expressions. For example, the Mathlib profile explains a
Euclidean-space definition as “d-dimensional Euclidean space over ℝ”, while
nested types use ℝᵈ. Return structured `LatexData`, preserving operand references;
the exporter retains the original expression evidence. Authored head notation
and source-syntax metadata take precedence. This hook is part of captured
presentation contexts, so later registrations do not change earlier captures.

`print_restriction` returns `Option RestrictionPresentation`, containing the actual `binder : FVarId` and an optional `replacement : Option Tex`. A replacement certifies a complete restricted binding, including its real domain and the variable it introduces. Construct it compositionally with `textOf`, `tex!` and typed `Tex` operations so references and fallback fragments survive. The original predicate, binder identity and source evidence remain retained; later restrictions stay in source order. Return `replacement := none` to use the ordinary restriction wording. Do not select a binder by its printed name or reconstruct a domain by parsing TeX.

Declaration headers use the same restriction and binder-group callbacks. A bound
may move into Parameters only when it concerns one parameter and its proof is
unused by the definition, result type, or later parameter/field types. Coupled
conditions remain Hypotheses. Groups retain all original parameter and proof
records in `sources`; an unrelated or referenced proof stops grouping. The
Mathlib profile uses real intervals for canonical literal bounds and retains the
natural-number domain explicitly. Authored notation and type annotations remain
authoritative. This is shared compiler composition, not a PDF layout rule.

The planner preserves the declaration's context order. Ordinary parameter and
hypothesis runs keep their category headings; an interleaved context uses one
neutral `Policy.contextLabel` (default “Given”) instead of repeating headings.
Every binding and hypothesis remains present, including proof dependencies.

The Mathlib profile presents a single constrained extremum as a set
comprehension: `inf {C ∈ D | P(C)}` when the objective is the variable, and
`inf {F(C) | C ∈ D, P(C)}` otherwise. Recognition uses Lean expressions,
including standard scalar inclusions, rather than matching displayed names.
Longer index telescopes and tall objectives keep an optimization
layout with normal alignment spacing. The rule composes typed `Tex` fragments;
neither backend recognizes particular declarations or reconstructs their bounds.

`Registry.ProfileSnapshot` captures named hooks and declaration-owned annotations at selection time. `Export` separately retains notation, view and field-name state. See [profile experiments](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/experiments/PROFILES.md) for the implemented isolation tests. Selection now also stores/restores `LeanTeX.PrinterSnapshot` for expression/application dispatcher registrations. The independent [architecture recheck](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/reviews/ARCHITECTURE_RECHECK.md) records later-rule priority/tie/erase execution and the limits of the tested capture cases. New registries must be included in selection-time capture, not read opportunistically from the final environment.

## Preserve source and explicit annotation intent

`LeanPrint.Source` captures source through Lean command ranges. The local `sourceEntries` list controls reference-document selection; persistent `authoredSpans` retains ownership across imports for explicit `#render` selections. An unavailable span remains distinct from generated Lean text and needs an honest absence reason. Its elaborator wrappers mark explicitly authored type ascriptions and coercion syntax with `LeanPrint.explicitType` metadata, while leaving inferred types and inserted coercions unmarked. The marker is presentation evidence, not a kernel-semantic distinction.

A consumer must never infer that a type annotation was written merely because Lean knows the expression's type. Test `(0 : Nat)` against an inferred zero and retain the distinction through compact exports. Source reference mode must use captured text; generated fallbacks are separately labeled.

## Select declarations and migrate existing documents

For a new editor or publication host, use `LeanPrint.Compiler.compileDeclaration`
or `compileDeclarations` at the actual elaboration snapshot. They return checked
typed results and canonical selected-document JSON without filesystem IO or
document registration. `capture`/`captureFrom` and `compile` separate snapshot
capture from execution. See [HOST_INTEGRATION.md](HOST_INTEGRATION.md) for the
public API, identity rules and LiveVerso handoff. The commands below remain
supported for batch authoring.

`LeanPrint.Export` currently provides inherited commands:

- `@[tex]` or `@[tex "Title"]` selects a declaration.
- `#render name` (optionally `as "Title"`) selects an existing declaration, including an imported one.
- `#render_note "Prose with $math$"` inserts an authored paragraph in source order.
- `#render_group [first, second] as "Shared heading" note "Optional context"` selects complete checked declarations under one editorial heading. The group does not assert a mathematical equivalence, and each member keeps its own identity and source evidence.
- `print_convention r"\sum^{\mathrm{fin}}" := "Explanation"` records a notation convention for the first visible mathematical use in a legacy-style document.
- `#export_document plan "file.json" title "Title"` exports the validated canonical plan; import `LeanPrint.Compile` for this command.
- `#export_document plan reference "file.json" title "Title"` exports the reference plan.
- `#export_document pretty "file.json" title "Title"` exports the inherited polished JSON.
- `#export_document reference "file.json" title "Title"` exports reference entries. The bare command defaults to reference.

On a declaration, `@[tex]` captures after compilation, so sibling name/notation annotations are available regardless of their order in the declaration's attribute list. A separate `attribute [tex, tex_name ...] name` command follows Lean's left-to-right command behavior: put presentation metadata before selection there. `tests/profiles/SelectionOrder.lean` checks this distinction.

The inherited exporter and `LeanPrint.Bridge.LegacyDocument` retain legacy JSON and logical decoration during migration. Their existence is not evidence that every source command, scope provenance record or reference entry has already been converted to the new typed contract. Keep migration interpretation on the Lean side; do not build a second mathematical decoder in a backend.

`prettyDocument` captures final global declaration annotations and views once for the paper, while each selected entry retains its scoped notation, active instances, and local printer state. An embedding host using `prettySelectedDocument` can pass `captureDocumentPresentationContext env` to obtain the same document-wide global style for singleton or batch selections. Omitting that optional context keeps a selection frozen at its capture point. The compiler's separate `PresentationContext` API remains the appropriate immutable context for LiveVerso requests.

## Integrate Verso without modifying it

`LeanPrintVerso.Generic` offers `formulaInline`, `formulaBlock`, `literalInline` and `paragraph` polymorphic in `Verso.Doc.Genre`. These use native math/code/text nodes. A native math node carries TeX only, so keep the original `Formula` alongside it if provenance or navigation is needed.

To assemble previously planned blocks, use `PlannedDocument.ofBlocks`. It preserves their presentation and occurrence identities and derives coverage and fallback diagnostics for the emitted blocks. Pass an explicit selection inventory only when the host has one; the default reports selection completeness as unknown. Validate the resulting document at the normal output boundary. Repeated blocks still need distinct occurrence identities; assembly does not silently rename them.

`LeanPrintVerso.Manual` registers external block and inline formula extensions with native HTML/TeX callbacks and CSS assets. `Generic.projectDocument` retains hierarchical sections/inclusions; `projectFlatDocument` explicitly reports hierarchy loss for an embedding surface that cannot represent parts. `LeanPrintVerso.Interactive.declaration` embeds a plan panel with native fallback children through the Manual genre's public extension API. `withRuntimeAsset` lets the host supply its browser runtime. This does not modify upstream Verso or replace its dispatcher.

`LeanPrintVerso.Blog.components` registers native Page/Post formula components. The optional Slides adapter uses the public HTML extension constructor and exposes no Slides TeX backend. Built-in Verso math nodes retain TeX only: preserve `Generic.Projection.plan` if the host also needs source or navigation evidence. See the maintained native fixtures in `packages/verso/tests` and `packages/slides/tests`; generic projection alone does not establish a complete Blog site or upstream Blueprint integration.

`LeanPrintVerso.TeXBody.renderWithTrace` returns an embeddable native `Verso.Output.TeX` body plus the canonical traversal trace. Its `defaultStyle` supplies component macros without a document class, fonts, page geometry or running headers. `LeanPrintVerso.Examples.Article` assembles the maintained article example. The older `RenderTeX` API forwards to that example for compatibility. The optional package's `leanprint-tex` executable renders saved plans through this example and invokes external LuaLaTeX for PDF. See [the PDF example](../examples/pdf/README.md). Python remains a validation oracle; browser projection uses TypeScript/KaTeX. Neither browser dependencies nor Verso belong to the root Lean-only core.

Native layout wraps typed generated-code operands with the standard `\LeanCode`
encoding at `PrintMathCodeWidth`, which hosts can override. Custom visible TeX
remains authoritative. The default reserves one third of the available mathematical
width per operand, leaving room for neighboring operands and delimiters. This
can make opaque expressions taller; the adapter retains their complete text,
uses the surrounding math style for script sizes, and leaves canonical TeX and
the traversal trace unchanged. Scope pagination measures the rendered chain of
introductions through its first condition before starting a frame. A lead taller
than a page may split. The measured prefix reuses rendered nodes without another
semantic traversal; deeply nested scopes repeat prefixes in the generated TeX.

`web/lean-compiler.ts` supplies a concrete `createLeanCompiler` service using Lean's public stdin compiler. Pair it with `LivePlanClient` to bound execution to one active and one replaceable pending request and reject stale or mismatched result envelopes. The service supports selected whole documents (`selectionKey: "document"`) whose unsaved source imports `LeanPrint.Compile`; it starts a fresh Lean process for each request. The host must provide complete transitive dependency identity for permitted imports. This is a bounded whole-document adapter, not an incremental editor server or a measured latency guarantee.

`web/mount.ts` mounts the canonical plan into an isolated browser container. Each mount accepts optional `resolveLink`, `onActivate` and `onPreview` bindings; no global URL or application action is assumed. Callbacks receive semantic target identity and declaration/occurrence/formula context. Exact local source locations must come from the host's source information, never from parsing visible TeX or treating an FVar ID as a source range. Ownership-stop groups prevent a parent operator target leaking into unrelated nested expressions. The renderer assigns a formula-local `data-lean-frag` ordinal alongside the semantic target ID; event routing uses that exact fragment so repeated uses do not resolve to the first matching ID. Hosts still receive the compiler occurrence and surrounding formula context. The [architecture review](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/reviews/ARCHITECTURE_RECHECK.md) records compiler/browser checks. Some parent-owned TeX command segments remain callback-only; other resolvable atoms can use ordinary links. Native PDF has declaration anchors but no term-level host resolver and does not bind semantic terms to PDF destinations.

A new genre should first use generic nodes where possible, then its public extension points when richer behavior is needed. Do not replace a genre's dispatcher or copy upstream private handling. Preserve source provenance, render errors and any unsupported boundary explicitly.

## Validate an extension

Map the change to the relevant [feedback requirements](FEEDBACK.md). At minimum, provide one intended case and one meaningfully nonmatching case; assert original binder/field/source retention; exercise independent consumers if shared presentation changes; inspect real output when geometry changes. For an unfamiliar backend command, record support explicitly rather than allowing TeX/HTML to disagree silently.

Run `python3 scripts/validate.py --suite lean` for isolated hook/import/snapshot checks. Structured-printer regression fixtures live in `tests/printer_structure/Structure.lean` and `Integration.lean`; predicate capture and dictionary fidelity have separate fixtures in that directory and `tests/profiles`. Native genre fixtures live in their optional packages, and physical layout tests are under `tests/test_native_*.py`. These checks cover different boundaries; a callback or printer test does not replace a rendered-document check.

## Proof hosts and partial profile rules

A proof authoring system can extend LeanPrint without moving its proof language
or proof-status model into the mathematical compiler. Use
`LeanPrint.Compiler.compileProposition expression occurrenceId` in a
`TermElabM` local context for a fully elaborated proposition. The result has the
same `DeclarationCompilation` packet as declaration compilation, with
`sourceKind = "open-proposition"`, explicit source absence, and no manufactured
kernel declaration. This is presentation of an assertion, not a claim that it
has been proved. Unresolved expression metavariables, loose bound variables,
`sorry` expressions, non-propositions and empty occurrence IDs are rejected.
The transitive local dependency context includes local let values as displayed
defining equations and preserves binder identities. Core-only rendering
disambiguates repeated local names; optional profiles can supply richer names.
Proposition packets carry the active declaration-local browser macros and the
same semantic navigation fragments as declaration compilation. Compilation uses
the current environment/options; hosts rendering historical steps must restore
that step's elaborator context first.

For native TeX, `LeanPrintVerso.TeXBody.renderStatement plan occurrenceId`
returns a `StatementFragment` through the existing validated native traversal.
Its `block`, optional `paragraph`, and optional `continuedParagraph` exclude
declaration headings and outer context rows. Retain the compilation packet for
context, evidence and assets; include its assets and `defaultStyle` in
the host document. Lookup requires one theorem/open-proposition selection and
rejects missing selections and definitions. Hosts already rendering a complete
document can reuse `Result.statements` instead of rendering it again.

`Hook.firstSomeM` explicitly composes partial recognition callbacks, in the same
priority/activation order as `getAll`: `none` tries the next callback, while
errors propagate. `get` continues to select a whole-policy override, even if
that callback declines a particular input. Existing consumers keep their
previous dispatch behavior; introducing composition at a call site is a
separate semantic change. Register ordinary notation and typed mathematical
printers through existing profile interfaces. Proof sequencing, authored step
syntax, automation, branches, and outstanding obligations belong to the proof
host. These APIs address FB-02, FB-03 and FB-05 without adding a plug-in manager
or a proof engine dependency to LeanPrint.
