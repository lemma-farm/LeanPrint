# LeanPrint specification

Status: implementation contract, 14 October 2026. This document defines required behavior; it is not a claim that every requirement has passed. [Acceptance](ACCEPTANCE.md) is the completion gate. [Feedback](FEEDBACK.md) records the user's direct corrections and their provenance. [Inspirations](INSPIRATIONS.md) separates code reuse from design precedents.

## 1. Purpose and completion boundary

LeanPrint turns elaborated Lean mathematics into readable mathematical presentations and literal source references. One interpretation must support printed TeX/PDF, HTML, multiple Verso genres, and interactive previews. A mathematician unfamiliar with Lean should be able to identify variables, hypotheses, conclusions, definitions and dependencies without losing access to the actual source.

The first implementation is complete only when it regenerates the existing selected mathematical outputs, executes the imported regression corpus, passes the external-adapter tests, and records visual and independent architecture review. A functioning small demo is not current-output parity. Pending or skipped required checks leave the project incomplete.

Hard constraints:

1. No change to upstream Verso, copied upstream dispatchers, shadow modules, dependency-source patches, or hidden assumptions that all genres inherit Manual. Existing external APIs are the integration boundary.
2. No modifications to AnalysisDefs or LiveVerso in this task. Their source and build trees are shared, concurrently used inputs. New test overlays, generated outputs and caches belong to LeanPrint or owned temporary directories.
3. Mathematical interpretation happens once. Python, TypeScript, TeX macros and genre adapters do not infer quantifier scope, rewrite inequalities, infer typeclasses, identify record fields or recover mathematical meaning from strings.
4. The Lean-only core builds without Mathlib, AnalysisDefs, Verso, a browser, Python or a live editor session. Profiles, transport and hosts depend inward on it.
5. Meaning, binding identity, actual notation scope and literal source provenance survive presentation. Authored prose, notation conventions and generated mathematics have distinguishable origins.

Required deliverables include a standalone private repository, library packages and authoring APIs, a Lean-native production exporter/CLI and an optional Verso-native TeX adapter, live-runtime integration primitives, real genre examples, a portable regression corpus, full-output validation, installation documentation and preserved attribution/licenses. Python is optional interim/test infrastructure, not a required production rendering dependency. Full proof animation, automatic proof explanation, arbitrary natural-language equivalence checking, multilingual prose and a universal document framework are future work.

## 2. Author experience

### Existing authoring contracts

Preserve or explicitly migrate the existing native APIs with tested compatibility:

- `@[tex]` and `@[tex "Title"]` select a declaration without supplying a replacement mathematical statement.
- `@[tex_name ...]`, declaration-local displayed parameter names, `@[tex_notation ...]`, and native notation `@[renders_as ...]` control display with operand completeness and scope checks.
- `#render Existing.declaration as "Title"` selects an imported declaration without copying or editing its owner. Selection order belongs to the document, not the imported module.
- `#render_note` inserts authored prose in selection order; `#render_group` gives a contiguous set of checked declarations one editorial heading while retaining each declaration's identity, references and source. A group is not a claim that its members are mathematically equivalent.
- `#export_document pretty ...` selects the polished presentation. Bare/default export and `reference` retain literal source behavior. The new typed-plan export is versioned separately; migration cannot silently reinterpret schema 2.
- Structure field annotations, registered reversible coordinate views, local unpacking, inherited fields, HTML macro requirements and section organization remain available through reusable mechanisms.

The surrounding document remains a native Verso document. Small roles/directives insert a statement, expression, reference or named view. Genre adapters choose how that insertion fits their host; authors need not adopt a replacement document AST to display one theorem.

### Literal and mathematical views

Literal source is independently accessible and is the default reference presentation. Exact source includes author names, modifiers, annotations, notation definitions, bodies, proofs and available source ranges. A “Written as” mathematical view is separate. Lean pretty-printer output must be labeled as generated Lean; it is not an exact source slice.

Imported declarations retain their actual owner/module and available location. If exact source is unavailable, the artifact records absence and offers a generated Lean fallback; it must not invent source text or a current-file range. Unsupported mathematical vocabulary produces intelligible Lean and a diagnostic. An explicit strict-publication policy can reject fallback, but cannot silently omit it.

Selection inventories distinguish selected, rendered, fallback, unavailable and omitted material. Generated helpers and unselected imports need not become document entries. The full source reference explains the boundary of per-declaration indexing, including macros and mutual blocks.

## 3. Architecture and packages

```mermaid
flowchart TD
  L[Lean environment, expressions and source observations] --> E[Extraction and provenance]
  P[Notation and mathematical profiles] --> C[Mathematical interpretation]
  E --> C
  C --> M[Typed mathematical document]
  M --> Q[Shared presentation planning]
  Q --> A[Versioned immutable presentation artifact]
  A --> T[Optional Verso TeX AST / public TeX callbacks]
  A --> H[HTML / KaTeX emitter]
  A --> V[External Verso genre adapters]
  A --> W[ProofWidgets / live adapter]
  R[Snapshot and cancellation runtime] --> W
```

The mathematical document owns mathematics, declaration/field presentation and references. Verso continues owning prose, document hierarchy, cross-reference infrastructure and genre-specific behavior where its public API supports them.

| Layer | Responsibility | Forbidden dependencies/behavior |
| --- | --- | --- |
| Core | Typed identities, origins, scope, document and presentation-plan contracts, validation | Mathlib/AnalysisDefs/Verso imports; host/session handles in serialized values |
| Extraction/compiler | Read Lean declaration/structure metadata, capture available literal source and source annotations, elaborate expressions and preserve scope | Parsing mathematical meaning from rendered strings; fabricated source evidence |
| Rule registry | Persistent imported/scoped rules, priorities, deterministic ties, binder-safe matching, registration validation | Mutable process-global state as the authoritative registry; later scopes altering earlier captures |
| Mathematical profiles | General mathematical vocabulary and explicitly justified presentation conventions | Target-paper names in generic rules; implicit equivalence claims |
| Project profiles | AnalysisDefs/paper vocabulary, titles and local choices | Semantic switches in emitters; changing owner source to render imports |
| Planning | Compose logical scopes, conjunctions, fields, connectors and legal break opportunities once | Geometry-dependent mathematical transformations |
| Emitters | Verso-native TeX AST/callback production emission in an optional package; browser-native HTML/KaTeX; escaping, typography, measuring, wrapping, pagination, assets | Reconstructing missing scope or choosing a mathematically different view |
| Host adapters | Embed artifact in Manual, slides, Blueprint, blog/basic documents and live/editor hosts | Upstream modifications or copied dispatchers |
| Runtime/build | Snapshot envelopes, cancellation, cache invalidation, output orchestration and measurements | Treating cancelled/stale/partial work as current complete output |

A migration bridge may accept the old schema at one boundary. It must be strict about unsupported/missing semantics, preserve raw evidence where needed, and produce the same typed contract as new extraction. It is transitional infrastructure, not permission to retain parallel Python and TypeScript semantic engines. Compatibility exporters may preserve schema 2 while schema 3 becomes the shared consumption contract.

## 4. Core data contracts

### Identity and origins

Represent at least declaration identity, document occurrence identity, binder identity, field identity and expression occurrence identity separately. Two appearances of `x`, or two fields named `u`, must not become the same object because their labels match. Stable identity is guaranteed within an immutable artifact; cross-edit identity is promised only when derivable from unchanged semantic/source context, not from printed TeX.

Origins distinguish exact source, generated Lean, elaborated expression, authored exposition and registered presentation rule. Source positions include file/URI, module and validated UTF-8 byte ranges where available. Source annotation evidence records explicit annotations/coercions independently from an expression's inferred type. Hover/reference information belongs to semantic occurrences, never to hidden TeX strings that a second consumer must strip.

Core references use portable identifiers and data. LSP/ProofWidgets RPC references live in a session-local adapter map. Missing original source is a representable state with a reason; an empty string must not masquerade as recovered source.

### Mathematical structure

Preserve function applications, binders and restrictions, implication/conjunction/disjunction/equivalence structure, local definitions, structure fields and inherited conditions. Every display abbreviation retains references to all original members and dependencies. A presentation can include trusted TeX leaves as an explicitly limited expression-rendering boundary, but surrounding logical meaning is typed; TeX is not reparsed into semantics.

A declaration records its kind, owner, displayed title/name, parameters, body/statement, comments, fields and proof-status metadata when available. A document records selection/order, sections, styles, assets, diagnostics and coverage. A plan records the chosen shared interpretation plus alternative legal layouts and semantic break opportunities. Layout alternatives must render the same mathematical content.

Selection-time scoped notation and active instances remain attached to an occurrence. A complete paper may additionally use a separately captured final global annotation/view context, which the host can reuse for singleton and batch rendering. An incremental host's captured context is immutable until that host explicitly replaces it. Authored notes and convention explanations are document blocks, never inferred mathematical declarations.

Source commands and mathematical document items are separate inventories.
`@[renders_transparently]` marks native Lean notation used only for convenient
source syntax: it adds no display rule and no standalone mathematical item.
Its elaborated uses retain the existing expression presentation; its exact
source remains in reference exports and explicit source requests. The marker
and `renders_as` are mutually exclusive. Unmarked notation is not silently
reclassified, and mathematical definitions are never suppressed by this rule.

### Serialization and validation

Every exported artifact has an explicit schema version. Consumers reject unsupported versions and malformed required structure with a diagnostic. Validation checks uniqueness/referential integrity, in-scope binder use where represented, source-range validity, selected-entry coverage and completeness. JSON object ordering is not a semantic input. Deterministic serialization makes cache keys and review diffs meaningful.

Versioned interchange contains no hidden external mutable state. Cache identity includes toolchain/profile versions and semantic context. Compatibility behavior must have a declared version boundary and tests; silent guessed defaults for omitted semantic fields are prohibited.

## 5. Semantic transformations and author corrections

The feedback IDs below link to [the evidence ledger](FEEDBACK.md).

- **Scopes and notation (FB-05):** use active local/scoped/global registrations, priority followed by deterministic registration order. Capture each declaration's rendering environment. Native notation operands are in source operand order, not necessarily application argument order. Reject omitted computational operands and capture-unsafe patterns. Elaborated matching does not prove the author used that spelling.
- **Explicit types (FB-06):** type subscripts/indications arise from source-authored annotations or coercions under the selected convention. Do not synthesize an annotation because Lean inferred a numeral's type. Explicit and inferred zero examples must remain distinct through every transport/backend.
- **Names (FB-07):** source spelling, binder identity and display alias are separate. Honor short/Greek mathematical names and operator styling without string replacement or collision. Literal source preserves underscores and original names.
- **Destructuring (FB-08):** use constructor/field metadata for products, single-constructor structures, nested coordinates and inherited data. Preserve dependent field types and local scope. General multi-constructor matches are not records. Reversible coordinate presentation is registered and validated; names `.x`/`.t` are not evidence.
- **Restrictions and quantifiers (FB-09):** compact adjacent restrictions without changing dependency order or discarding proof binders used later. Alternating quantifiers retain order. Width changes placement, not scope. Every compact binder retains original source members.
- **Conjunctions/chains (FB-10):** combine inequalities only when elaborated operands and compatible relations justify a chain. Matching printed labels is insufficient. Retain original conjuncts. Singletons do not create redundant list wrappers. Connector wording is planned once according to context.
- **Mathematical profiles (FB-03/12):** preserve noncanonical measures, norms, base points, domains, filters and record receivers. Suppress a conversion only under an explicit valid rule. Unknown/infinite extended-real values do not acquire a silently erased `toReal`. Standard partial application, limits, finite indices, averages and compatible normed-space descriptions are reusable profile rules.
- **Source reformulation (FB-03):** changing a mathematical declaration is separate from presentation. Definitional equality checks cover only their stated domain. A non-definitional mathematical equivalence requires its own proof/justification and may not be smuggled in as notation.

Presentation rules are trusted code. Kernel checks of source transformations do not certify arbitrary TeX strings or authored prose. Preserve rule provenance and document this trust boundary without claiming semantic guarantees the implementation cannot establish.

## 6. Output and genre behavior

### TeX/PDF

The production TeX path follows Verso: construct `Verso.Output.TeX` and use `Doc.TeX` / Manual public TeX callbacks in the optional Verso package. The mathematical core remains Lean-only. Do not build a duplicate standalone TeX framework. Lean-native command-line orchestration invokes this adapter and an external TeX engine to produce PDF. Python rendering remains an independent reference oracle/test harness during migration; its existence or passing tests do not establish that the native production path works.

Generate the whole selected document, coverage audit and diagnostics. Support long formulas and multi-page records through semantic break opportunities and measured layout. Keep related labels/conditions together when possible, while allowing long declarations to paginate. Unknown/fallback material remains visible unless strict publication deliberately fails.

Default style reflects feedback: description before technical metadata; subdued source metadata; blue sans-serif nonbold field identifiers; section headings above declaration headings; consistent delimiters and baselines; existence/let content outside narrow label margins. Exact colors/fonts/margins are configurable styles, not semantics. Do not shrink formulas arbitrarily or use declaration/page-specific pagination patches.

Artifacts include TeX and PDF, reproducibility metadata, an audit and page previews for inspection. The build reports TeX failures, missing assets and overflow explicitly. Reproducibility tests fix relevant environment/timestamps and distinguish semantic output from volatile tool metadata.

### HTML/live

Use the same consumed plan and formula conventions. Provide whole-document scrolling and selected-entry views, precise atom/declaration references where provenance exists, accessible source fallback and selection/omission visibility. KaTeX macro requirements derive from registered assets, not hidden backend lists of mathematical names. HTML escaping and TeX escaping are format responsibilities.

Test wide and narrow viewport layouts, formula overflow, long fields, source blocks, hover identity, navigation and JavaScript errors. Screenshots supplement structural assertions; a snapshot alone does not establish fidelity.

### Verso forms

Required integration tests cover actual Manual documentation, Slides, and generic/basic document content using native public extension points; Blueprint/blog/docstring/literate integration must have either actual host smoke tests or documented public-API fallback tests preserving mathematics and exact source where available; a successful fallback does not claim the full host package or rich opaque metadata is supported. Docstrings/literate content and live preview must preserve a useful fallback when custom payloads cannot cross a genre conversion. A Manual-only block is not a universal adapter.

Each adapter declares capabilities: native mathematical blocks, inline insertions, references, assets, source fallback, PDF behavior and live support. A genre that does not expose a feature receives an honest fallback or an explicit unsupported diagnostic. It must not silently drop semantics. No feature may depend on a pending upstream PR. Contributions adding better public hooks are optional later improvements.

## 7. Runtime, caching and build orchestration

The immutable snapshot envelope is separate from the presentation schema. It includes URI/module, editor version, source digest, selected declaration/offset, import/profile/toolchain identity and request generation. A result may publish only against its exact current snapshot. Recheck after RPC/work completes; cancellation alone is insufficient because completion can race cancellation.

Unsaved buffers are first-class inputs. Work can proceed against an in-memory URI without saving or rewriting the author file. Prose responsiveness, selected mathematics, whole-document rendering and full Lean checking are distinct operations with explicit status. A previous valid view can remain visible as stale, but must be labeled and cannot overwrite a new valid result. Bound queues and cancel superseded work.

Caches include all semantic inputs, not just declaration names or source text. Changes to imports, notation scope, profile configuration or toolchain invalidate relevant entries. Cache failures must be distinguishable from semantic errors; rebuilding through the normal path is acceptable, inventing partial mathematics is not.

Measure cold startup, Lean elaboration, extraction/planning, serialization/transport, browser rendering and total time to visible output separately. Historical LiveVerso measurements are context, not new LeanPrint benchmarks. Record machine/toolchain, corpus hash, cold/warm conditions, repetitions, failures and distributions. The first gate is reproducible complete measurement; numerical budgets require an observed baseline and cannot be retroactively invented.

## 8. Validation and release discipline

[ACCEPTANCE.md](ACCEPTANCE.md) defines numbered gates. Tests combine independently specified expectations, kernel comparisons where applicable, malformed/scope tests, imported legacy fixtures, backend consumed-plan parity, full target regeneration, browser and PDF visual inspection, reproducibility and independent architecture review.

All six existing target drivers and three examples are part of required compatibility. Large documents may run in a slow suite, but a quick suite is not a substitute for the release gate. A captured old artifact verifies an emitter/bridge; it does not verify fresh Lean extraction. Reports distinguish replay, migrated fixture execution and full source regeneration.

Failures, skipped tests and untested capabilities remain explicit. Passing synthetic tests cannot be reported as broad Mathlib support. Full-target counts, selected/omitted inventories and source-proof placeholders are reported without interpreting placeholders as new proved mathematics.

Public API and schema changes require documented migration and focused tests. Preserve third-party licenses and exact reused-code origins. Independent agents review dependency direction, transformations, semantic/format separation, error behavior, attribution and actual evidence. Review comments must be resolved or recorded as outstanding blockers before claiming completion.

## 9. Implementation pins and feasibility evidence

The current root toolchain is `leanprover/lean4:v4.35.0-rc2`. Optional package configurations pin Verso to `9f8096e40b31715b1d8d5997f15a0bd832f7e37d`, ProofWidgets to `4c70ac059693669e5756e32a7a94b57ee1e99dc5`, Mathlib to `065356127b1dc0016f66b7283ce0ce2c4055aa55`, and Slides to `5326d4f24c94604d8cd82257593aa51ccb0291f1`. The lock manifest must record resolved revisions. These are reproducibility inputs, not promises of compatibility with untested future versions. Blueprint host compatibility and pins must likewise be recorded by adapter experiments.

The actual core implementation uses `LeanPrint.Core.Formula`, `Origin`, `SourceSpan`, `Binding`, `Logical`, `Declaration`, ordered `Document.blocks`, and `PlannedDocument`. A formula retains TeX plus optional generated Lean fallback, binder references, exact source where known and raw evidence. `MathFragment`/`NavigationTarget` carry a separate nested reference tree whose text concatenates exactly to plain TeX. `FormulaPart`/`EquationParts` keep the two sides of a defining equation separate so a mathematical LHS is never mislabeled as generated Lean when the RHS falls back. Planned occurrence keys combine document/inclusion path, declaration identity and structural path; repeating a declaration retains semantic identity but creates distinct output targets. Scope/let/group nodes are typed; the original logical tree is retained separately from planned layout. This intentionally strengthens the existing expression printer without pretending that TeX leaves are a fully typed mathematical AST. The canonical artifact is schema 3, contract version 3: declarations occur once inside ordered blocks and carry explicit selected field presentation and declaration introductions. Readers retain versions 1 and 2 with their historical editorial choices; version 1 also checks its redundant declaration index. Newly emitted plans omit that duplicate. Original source descriptions, signatures and logical evidence remain available even when a different presentation is selected. See the editorial contract in [EXTENDING.md](EXTENDING.md). Legacy schema 2 enters through an explicit bridge. Public APIs and example code are documented in [EXTENDING.md](EXTENDING.md).

The initial [runtime feasibility probe](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/experiments/RUNTIME.md) demonstrated one real exported declaration passing through independent TeX/PDF and KaTeX emitters with the same scope/group input: six formula leaves and five branch items. It is a migration/layout feasibility result, not all-target coverage, live integration or visual parity. It identified declaration-local macro maps and snapshot envelopes as distinct concerns.

The [ProofWidgets experiment](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/experiments/PROOFWIDGETS.md) exercises the pinned expression-presenter API and compiler handoff. That supports an optional editor adapter without moving RPC context into durable documents. Its focused Lean check does not establish actual infoview/browser rendering.

The corpus captures working-tree bytes and historical artifacts independently; [BASELINE.md](BASELINE.md) records that capture is non-atomic and source workspaces are dirty/concurrent. Copied hashes identify the snapshot. Old artifact equality and fresh-source regeneration are separate gates. Narrow differences demanded by later explicit feedback, such as real type markers on explicit annotations, require a reviewed reason and independently specified new expectation.

Independent review identified source identity, compact references, proof-valued lets and explicit-real annotations as high-risk migration cases. Their mandatory regression examples are listed in [ACCEPTANCE.md](ACCEPTANCE.md). Experiment reports and independent reviews can refine implementation techniques, but cannot silently relax user constraints or rename unfinished requirements as future work.

### Scoped profiles after feasibility experiments

`LeanPrint.Hooks` now provides typed `Hook` handles backed by `ScopedEnvExtension`, replacing all eleven former authoritative `IO.Ref` callback families. Registration stores declaration names/priorities; evaluated closures belong to that Lean environment. Dispatch is descending priority, then latest active registration. Local attributes and `open scoped` use Lean's scope restoration. The selected-callback `get` operation does not implicitly try subsequent callbacks on `none`; typed consumers own fallback/composition deliberately.

`ProfileSnapshot` captures callback names/priorities and complete name/notation annotation maps at selection time. Restoration preserves absence as well as presence, so later annotations cannot restyle an earlier selection. Snapshots serialize declarations and data, not closures or a retained environment. Existing native notation/view metadata remains separately captured. [PROFILES.md](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/experiments/PROFILES.md) records imported-profile isolation, local scope, priority, wrong-type rejection, serialization and repeated independent-environment tests. These results discharge the prior global-hook design risk; full output parity remains a separate gate.

### Transitional boundaries and open evidence

The production expression printer now composes structured `Tex.reference` and typed fallback nodes; the exporter converts these directly into `MathFragment` values. The initial marker decoder remains only for historical ingress, not the current compiler identity transport. Actual repeated/shadowed binder extraction, selected dispatcher capture and host browser routing have focused independent evidence in [ARCHITECTURE_RECHECK.md](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/reviews/ARCHITECTURE_RECHECK.md). That does not establish every mathematical rule or complete host/source-preview interaction; the final acceptance matrix retains those limits.

Source/coverage metadata, live host integration, fresh corpus builds and all native genre capabilities must be assessed against the latest implementation and validation reports. A source-level repair is not a passed regression. [The independent Sol review](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/reviews/SOL_REVIEW.md) records defects and concurrent repairs; [the acceptance checklist](ACCEPTANCE.md) identifies the next executable evidence without turning incomplete capabilities into roadmap scope.

## 10. Minimal production dependency budget

The user's latest steering makes dependency minimization a required design constraint: use Lean whenever reasonable, with Python permitted for interim work and testing. See [ADR 0002](decisions/0002-minimal-dependencies-lean-production.md).

| Capability | Allowed production dependency | Reason / boundary |
| --- | --- | --- |
| Core, extraction, profiles, planning and serialization | Pinned Lean/Lake and the retained LeanTeX source | Existing implementation language and necessary expression/metadata access; no Python or Verso requirement for core |
| Production TeX/PDF adapter and CLI | Optional pinned Verso package using `Verso.Output.TeX`, `Doc.TeX` / Manual public callbacks | Reuse the host typesetting pipeline; Lean implementation without a duplicate standalone TeX framework or Python prerequisite |
| General mathematical vocabulary | Optional Mathlib profile package | Only consumers requesting Mathlib notation depend on it |
| AnalysisDefs vocabulary | Optional project profile | Not installed/imported by generic core users |
| PDF compilation | A documented external TeX engine and declared TeX packages/fonts | Typesetting/pagination responsibility; no second PDF drawing framework |
| Browser mathematics and interaction | Browser JavaScript/TypeScript plus pinned KaTeX | Host-native runtime and mathematical typesetting; no React/Vite/frontend framework solely for this renderer |
| Verso forms | Optional pinned Verso/genre packages | Public host APIs; no root dependency on document hosts |
| Editor presentations | Optional pinned ProofWidgets | Only requested editor integration needs it; no session runtime in static core |
| Tests, migration comparisons and screenshots | Optional Python/Node/browser test tools | Development/validation only; do not expose as production installation requirements |

No GF/Dedukti/sTeX/Alectryon toolchain, LLM service, separate web framework, Pandoc/plasTeX pipeline or Python PDF library is introduced merely because it appeared in the inspiration survey. Prefer existing Lean libraries and the host's built-in facilities. Any new production package needs a specific capability justification and evidence that an existing dependency cannot reasonably provide it.

Migration acceptance must build and invoke the Lean-native CLI and Verso-native TeX adapter from an ordinary installed/checkout environment without Python, compare their consumed plans and visible output to independent oracles, and compile the resulting TeX. The Python CLI/wheel is an optional reference/test path. The native Lean/Verso executable is implemented; its measured acceptance coverage belongs in [VALIDATION.md](VALIDATION.md), separately from this architectural requirement.

### Final TeX pipeline decision

The user's subsequent explicit choice is to follow Verso's native TeX pipeline. This refines the language choice above: production TeX lives in the optional Verso adapter package and uses `Verso.Output.TeX` plus `Doc.TeX`/Manual public callbacks. A standalone parallel TeX document framework is not a second supported production route. The shared mathematical plan still controls meaning and wording; Verso controls document TeX composition through its existing extension points. Host-native package/preamble collection and the external TeX engine provide the remaining typesetting boundary. This does not authorize upstream modifications, a copied dispatcher or a core dependency on Verso.

## 11. Separate visual-paper plugin compatibility

The user explicitly assigns visual-paper production to a **separate Verso plugin outside LeanPrint**. LeanPrint must not acquire its publication graph/corpus, editorial-item model, proof-step system, glossary prose, figure system or reader-session state. Our responsibility is composable formula/declaration Verso blocks backed by the typed mathematical plan, accurate source/reference metadata, captured notation scope and public Verso asset integration. The host resolves navigation targets through its own resolver/callback.

A future compatibility fixture can embed one lemma in Manual, Slides and a mock reading panel, preserving mathematical content while changing only host placement and navigation. It adds no current release gate, runtime dependency or immediate schema field. [The visual-paper analysis](FUTURE_VISUAL_PAPERS.md) documents the inspiration and external ownership boundary.

## 12. Host-bound definition and term navigation

This is a **current composability API requirement**, following the user’s explicit request that clicking a definition/term be bound by the plugin/rendering host. It does not add a publication graph or visual-paper product to LeanPrint.

LeanPrint supplies semantic navigation targets with the available declaration identity, local-binder identity, source location and their context intact. These are distinct target kinds: a binder reference cannot silently become a declaration reference, and an unavailable source location cannot become an invented file link. Navigation targets are assigned from elaborated/source identity, never detected by matching mathematical spelling, TeX glyphs or displayed names.

Each render instance accepts its own host bindings, conceptually:

```text
resolveLink(target) -> optional URL
onActivate(target)  -> optional host action
onPreview(target)   -> optional host preview
```

These names describe the contract; concrete signatures follow the adapter’s implementation language. Bindings are optional and scoped to the render instance. There is no global navigation singleton, hardcoded editor URL, fixed site route or assumption that every target resolves to a theorem page. An adapter may pass immutable occurrence/context information alongside the target so the host can distinguish two inclusions of one declaration without changing its formal identity.

The host owns target-to-destination mapping. A Manual publication may resolve a declaration to a native document anchor; a static export may emit an ordinary hyperlink; an editor may open source; a separate visual-paper plugin may activate its reading panel. `resolveLink` enables native hyperlinks without JavaScript. An interactive host may additionally bind activation and preview, preserving normal keyboard and native-link behavior according to its host policy. With no binding, the mathematics remains readable and source/reference metadata remains inspectable; no fake destination is generated.

Binding navigation cannot change mathematical interpretation, captured notation scope or the source plan. Two simultaneous render instances must resolve the same semantic target independently without cross-instance state leakage. A hovered/clicked term must retain its intended occurrence and binder/declaration/source context rather than resolving the whole formula or a same-looking symbol. These requirements refine existing acceptance A04/A15/A16/A18; they do not create a graph-related release gate.
