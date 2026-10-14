# User feedback incorporated into the design

This ledger records user requirements, not claims that LeanPrint already satisfies them. “Evidence” gives direct user excerpts or an explicitly marked paraphrase; “Consequence” and “Acceptance” are design interpretations. Acceptance examples need independent expected results and real rendered inspection, not snapshots blessed from the implementation.

## Evidence and search coverage

Reviewed the local session indexes for both `/home/codex/.codex` and `/home/jaume/.codex`, then session metadata to identify AnalysisDefs/AnaLean, LeanPrint and LiveVerso work. Read actual user messages in the two rendering tasks and this redesign task; inspected relevant user messages in the comparator tasks below and the archived original AnalysisDefs task. Read the existing review/architecture summaries listed below. Did not inspect credentials or unrelated conversation bodies. Subagent instructions and assistant summaries are not treated as direct user preferences.

Session aliases below identify these exact local JSONL files; `P:364`, for example, means physical line 364 in P. They are local provenance links rather than portable dependencies. Dates are UTC. Sources remain outside this repository, and no raw chat dump is redistributed.

| Alias | Session ID / exact local source |
| --- | --- |
| P | `01a1228c-2653-7452-ae8f-54dbb5537291`; `/home/codex/.codex/sessions/2026/10/09/rollout-2026-10-09T21-22-52-01a1228c-2653-7452-ae8f-54dbb5537291.jsonl` |
| V | `01a1228c-ef19-7933-8d86-52ce62fb9fca`; `/home/codex/.codex/sessions/2026/10/09/rollout-2026-10-09T21-23-44-01a1228c-ef19-7933-8d86-52ce62fb9fca.jsonl` |
| R | `01a13b29-949f-7072-8ed4-7fa138cb7c51`; `/home/codex/.codex/sessions/2026/10/14/rollout-2026-10-14T16-05-43-01a13b29-949f-7072-8ed4-7fa138cb7c51.jsonl` |
| A | `01a12243-55ad-7382-9b0c-fa024b934902`; `/home/codex/.codex/archived_sessions/rollout-2026-10-09T20-03-20-01a12243-55ad-7382-9b0c-fa024b934902.jsonl` |
| C | `01a1313b-7d8c-7631-b7fa-fd3d5b74f370`; `/home/codex/.codex/sessions/2026/10/12/rollout-2026-10-12T17-49-04-01a1313b-7d8c-7631-b7fa-fd3d5b74f370.jsonl` |
| N | `01a137aa-c204-7d32-bc72-aafece4c1b60`; `/home/codex/.codex/sessions/2026/10/13/rollout-2026-10-13T23-48-20-01a137aa-c204-7d32-bc72-aafece4c1b60.jsonl` |

The rendering histories span 9–14 October 2026. Local access does not establish coverage of cloud-only/deleted conversations, attachments not opened here, or tasks lacking relevant metadata. Screenshot-only complaints are retained only when accompanying text specifies the concern; no unseen pixels are reconstructed. Concurrent work can append to these sessions after this review.

Secondary sources, read as implementation/reviewer observations rather than user instructions:

- `/home/jaume/Projects/AnalysisDefs/docs/reviews/navier-stokes/chat-evidence.md`: a prior broader seven-task review, including its separate coverage limitations and later hierarchy feedback.
- `/home/jaume/Projects/AnalysisDefs/docs/reviews/coarse-de-giorgi/02-clean-exposition.md` and `03-lean-exposition-recommendations.md`: natural exposition and proposed source changes.
- `/home/jaume/Projects/AnalysisDefs/docs/reviews/liveverso-grouped-fields.md`: field grouping retains original fields/sources; at that time browser integration was pending. It is evidence of a parity gap, not a completed integration.
- `/home/jaume/Projects/AnalysisDefs/tools/leanprint/README.md`: existing source/reference behavior, profile boundaries, syntax and limitations.
- `/home/jaume/Projects/Research/ChatGPT/LiveVerso/ARCHITECTURE.md`, `LEANTEX_INTEGRATION.md`, and `benchmarks/fixtures/navier-stokes/README.md`: existing transport, caching, performance boundaries and fixed corpus provenance. Historical implementation documents differ in age; none overrides later direct user corrections.

## Requirements

### FB-01 — A mathematician must be able to read it

**Evidence:** P:364 (9 October), “Our #1 goal, by far, is that a mathematician that is not a Lean expert can understand this.” Lists of variables/hypotheses were explicitly acceptable; fluent prose was not a prerequisite. P:471 asks for all existing statements and held-out statements with minimal local notation; P:9813 extends repair beyond individual photographed inequalities.

**Consequence:** Optimize a coherent mathematical presentation with held-out examples; keep a faithful literal mode available. Success is neither compilation alone nor resemblance to one CKN screenshot.

**Acceptance:** CKN, Heat, KdV, CoarseDeGiorgi and NavierStokes fixtures expose readable statements, meaningful names and visible assumptions; a previously unseen non-PDE example works without exporter/backend special cases. Human review records concrete defects rather than declaring the entire corpus beautiful.

### FB-02 — Reusable machinery; locally owned vocabulary

**Evidence:** P:562 requests “absolutely nothing of PDE(& ideally math!)” in the generic engine; P:1094 asks for annotation near Lean code rather than “in the end” where it could hide changes. P:3637 permits ad hoc notation only for paper/subfield concepts. C:1489 identifies common names across mathematical communities as the reuse criterion. R:389 again rejects corner-case monkey patches.

**Consequence:** Lean-only extraction and registration, reusable mathematical profiles, project vocabulary beside its definitions, generic layout, separate adapters and transport. Reuse existing operators before inventing aliases; do not make every function-shaped helper a universal abstraction.

**Acceptance:** Core compiles without Mathlib or AnalysisDefs; general quantifiers/derivatives/partial application work in unrelated examples; paper names occur only in fixtures/profile metadata. Adding a paper-specific name needs no Python/TypeScript semantic change.

### FB-03 — Meaning and all mathematical dependencies remain visible

**Evidence:** V:1849 says to retain the inner product if Lean has it; V:1851 says not to overfit. P:6380 rejects opaque letter changes; P:8153 asks whether a disappearing conversion is hidden or genuinely improved. P:9264 requests mathematical equivalence rather than merely naive type-theoretic similarity. N:4798 allows mathematically equivalent simplification, a later relaxation of N:9's exact-statement restriction.

**Consequence:** Treat mathematical source reformulation and presentation abbreviation as separate operations with separate evidence. Retain original expressions, binder identities, measures, domains, filters, structures and rule provenance. A pretty symbol is not a kernel certificate of its meaning. Do not silently erase a conversion just because it looks technical.

**Acceptance:** Noncanonical measures and norms remain distinguishable; `toReal` of unknown/infinite values is not dropped; different record receivers cannot collapse to one field name; source transformations have an explicit justification. A fixed inner product does not become a norm-square through a screenshot-specific rule.

### FB-04 — Literal source is a first-class mode

**Evidence:** P:1700 requests two export forms: polished mathematics and a Verso-backed reference showing Lean names, fields, actual notation declarations and a separate “Written as” preview. It explicitly calls literal rendering the default. P:8803,8822,8912 asks where square notation is defined and what was excluded. V:4470 asks unsupported Lean to look like Lean.

**Consequence:** Keep source slices, source ranges and selection/omission inventories apart from pretty mathematical views. Unknown vocabulary should have an honest literal fallback plus a diagnostic; publication can impose a separately declared stricter policy. The older README's publication hard-stop is implementation history, not proof the user withdrew the fallback request.

**Acceptance:** A notation reference shows its exact source and expansion with a separate math sample; imported symbols have discoverable owners; an unknown expression produces intelligible Lean, not a nested `PrintUnsupported{Lean.ParserDescr...}` error. No skipped declaration is silently counted as rendered.

### FB-05 — Scope and priority are semantic inputs

**Evidence:** V:4997 requests local registration and `open ThisNotation`; V:5213 specifies default priority with registration order for ties. P:1348,1380 requests native notation annotations with operand slots and math-mode handling; P:1413 accepts ordinary `ensuremath` instead of an extra flag.

**Consequence:** Capture the declaration's actual scope and environment. Rules need deterministic priority/tie order, operand validation and binder-safe matching. Source spelling and elaborated matching are distinct: do not claim an elaborated match proves which notation the user typed.

**Acceptance:** Two scopes render the same constant differently without leakage; later registration does not retroactively restyle an earlier captured declaration; reordered operands print in notation order; a partially applied or binder-containing pattern cannot capture an unrelated local variable.

### FB-06 — Explicit type annotations require source provenance

**Evidence:** V:7567 initially asks for a typed zero in a bound; V:7613 clarifies preview only; V:7663 requests a general subscript form for `(0 : ℝ)`; V:7760 gives the final answer: “Explicit annotations/coercions only”.

**Consequence:** Preserve a source annotation fact independently from inferred expression type. Do not infer annotation presence from the elaborated numeral or use bounded-quantifier compaction to invent it.

**Acceptance:** Explicit `(0 : ℝ)` receives the chosen type indication; an otherwise identical inferred zero does not. Source mode preserves the exact syntax. Both cases remain distinct through export, compact transport and both backends.

### FB-07 — Natural names without changing identity

**Evidence:** V:1341 requests operator-style default theorem names; V:1474 requests suppressing a leading hypothesis underscore with subdued styling. P:3974 wants symbolic theorem names in titles. V:7184 requests declaration-local variable display names. P:6639 requests `lam` → lambda; N:4939 requests eta; N:5012 prefers short local names in large formulas and operator styling for retained multi-letter names.

**Consequence:** Separate identifier, source spelling, display name and typographic role. Allow local aliases with identity-aware collision handling; never rename by raw textual substitution. Keep literal declaration/field names inspectable and underscores intact there.

**Acceptance:** Two shadowed binders named `x` remain distinguishable; `eta` is Greek under the mathematical naming policy; a constant `Amp` renders as an operator rather than multiplied letters; source mode still shows actual names. `_hq` styling does not remove its hypothesis.

### FB-08 — Destructuring and inheritance are structural

**Evidence:** P:4407–4619 develops `(x,t)`, products, structures and nested coordinates; P:5082 requires unpacking to remove the old data name from the local context. V:5919 identifies `z.x,z.t` clutter as motivation; V:8229 and P:6004 request coherent `extends` presentation.

**Consequence:** Use Lean constructor/field/binder metadata with explicit component identities. Keep aliases in scope, retain dependent field types and distinguish inherited data from conditions. General destructuring must not guess semantics from `.x`/`.t` names.

**Acceptance:** Product and single-constructor structure unpacking use the same abstraction; nested `( (x,y,z), t )` follows actual structure; two records do not share invented field aliases. An arbitrary multi-constructor match is not falsely rendered as a product. Inherited conditions are neither dropped nor duplicated.

### FB-09 — Quantifiers and restrictions read naturally without reordering

**Evidence:** V:5258–5260 asks short quantifiers inline and vertical scope bars when broken. V:8592 asks to avoid repeated parameter/hypothesis lists. P:9790 asks for bounds attached to quantified variables; P:10957–10969 allows short alternating quantifiers on one line. P:11060–11142 requests coherent “such that”/“satisfying” connectors.

**Consequence:** One canonical scope tree should represent binder groups, restrictions and their source members. Width changes only placement. Grouping must respect dependency order and proof use; source mathematical transformations require a separate justification.

**Acceptance:** `∀ n, N ≤ n → P n` can read “For every n ≥ N”; `∃ y, ∀ z, ...` stays in that order. A proof binder used downstream is not silently discarded by compaction. Narrow layout makes the same scopes explicit; wide layout may inline them.

### FB-10 — Conjunction and inequality presentation is compositional

**Evidence:** P:6026 requests one condition per line when “all hold” is used; P:7526 asks to join consecutive inequalities with shared terms. P:8725 removes a singleton wrapper; P:9915 replaces “All hold” with “the following hold”. P:10283 clarifies that removing bold concerns this connector. P:10726,10803 requests merged/redundancy-free connectors after “such that” and “Means”.

**Consequence:** Separate the logical conjunction and its original members from contextual connector wording and measured grouping. Chains require matching semantic operands and compatible relations, never matching rendered strings alone.

**Acceptance:** `a ≤ b ∧ b < c` can render `a ≤ b < c`; an unrelated middle term with the same pretty name cannot. Singletons have no list wrapper. Conditions remain one per line when a list is selected; “such that the following hold” is one connector, not stacked headings.

### FB-11 — Typography and layout express roles

**Evidence:** P:2530 asks for considered spatial organization; P:5714 keeps existence/let clauses out of the margin; P:5749 says a scope bar makes “Then” redundant. P:5781 requests nonbold names; V:3196 requests blue sans-serif field names. P:8602 requests section prominence; P:10642 requests alignment of “satisfying”. Latest P:10892 places description before Lean/LaTeX metadata. P:1775,6710,6965,7470 and A:8261 repeatedly criticize delimiter sizes.

**Consequence:** Define typographic roles and a shared layout vocabulary with backend measurement. Keep description near title, subtle source metadata, restrained connectors, consistent baselines and sized delimiters. Avoid arbitrary greedy breaks or shrink-to-fit formulas. Exact fonts/colors belong to configurable style, not semantics.

**Acceptance:** Short fields/quantifiers share lines when measured to fit; long formulas break at semantic opportunities without clipping. Section headings outrank declaration headings. Description precedes Lean/LaTeX metadata; field identifiers are blue, sans-serif, nonbold by default. Display is checked at both narrow/wide browser sizes and actual PDF pages.

### FB-12 — Standard mathematics should look standard

**Evidence:** P:3515,3577 requests reusable partial evaluation with dots; V:3822–3861 requests both argument orders. P:6116 requests `→ x`, including one-sided `0⁺/0⁻` limits. P:4034 permits systematic coordinate derivatives and finite index notation; P:7637 asks for analyst-style averages. A:7208 asks for the H¹ norm rather than its L² implementation. N:5093 asks for analyst-style normed-space hierarchy.

**Consequence:** Put domains, filters, coordinates, norm/measure choices and typeclass compatibility in mathematical profile semantics. Prefer standard named mathematical objects over expanded implementation types, but retain nonstandard conventions and independent structures.

**Acceptance:** Partial applications in either order get dots at the correct argument; left/right limits stay distinct. Compatible normed-space assumptions group as normed spaces; an unrelated norm/completeness instance is not silently called Banach. Finite-index notation keeps its exact bounds; averages retain normalization and measure.

### FB-13 — PDF and live views share interpretation

**Evidence:** V:4762,4783 requests the same primitives and limits; V:8626 says discrepancies should happen “as late as possible”; V:9476 again complains PDF improvements failed to reach LiveVerso.

**Consequence:** Export one semantic/presentation contract; keep mathematical rules and logical connector construction outside backend consumers. HTML wrapping/navigation and TeX pagination can differ. Compatibility fallbacks must not become second semantic engines.

**Acceptance:** Compare independently produced PDF/live consumed trees, not merely one flat TeX string. Bounded binders, grouped record conditions, limits, notation scopes and macros agree across both entry points; a backend cannot rebuild missing semantic content differently.

### FB-14 — Responsive preview with honest measurement

**Evidence:** V:9 asks near-real-time performance and faithful Verso, with explicit full rendering only if needed; V:1909 names it Refresh. V:5437 demands timing include the whole load. V:8734 reports slow startup; V:10028,10134,10876 requests sustained optimization; V:11456 selects new NavierStokes as a fixed optimization target.

**Consequence:** Separate prose, selected semantic rendering, whole-document work and explicit full check; version results; cancel obsolete work; bound queues; cache using actual semantic context identity. Record startup, elaboration, export, transport and browser paint separately and report end-to-visible latency honestly. Numeric budgets are engineering targets to define, not historical user commitments.

**Acceptance:** Unsaved prose remains responsive during a slow later Lean command; stale math is visibly labeled and cannot overwrite current results. Changing imports/notation invalidates prior semantic output. Fixed NavierStokes measurements include failures and hashes; a 2 ms prose timer is not advertised as total mathematical render time.

### FB-15 — Documents include imports, sections and navigation

**Evidence:** V:4200 requests native sections rather than `tex_section`; V:5231 asks clickable/hoverable definitions; V:6767 asks whole-document scrolling; V:6823 asks precise formula hover. V:9302 and P:8676 request `#render` of imported definitions without duplicating their source. P:8912 asks displayed notation definitions.

**Consequence:** Represent document selection/ordering and source links separately from declaration ownership. Carry per-fragment reference information and stable identities through rendering. Use structured document extension points rather than having the formula printer assemble an entire document.

**Acceptance:** An imported definition appears in document order with original source provenance; it does not acquire a fabricated declaration name. Hovering `c` targets its intended atom, not the whole theorem. Whole-document and selected-declaration views agree; notation definitions and omitted entries are discoverable.

### FB-16 — Verso integration must use public extension points

**Evidence:** R:128 wants eventual structured Verso integration; R:222 requires interaction with its forms, including docs/slides, without modifying any Verso code; R:254 approves this direction. R:389 requires feasibility experiments, measurable objectives, legacy examples, extensive independent reviews and credit.

**Consequence:** Keep the Lean presentation package independent, and build genre/document adapters with public APIs. Mark feasibility limits explicitly; do not disguise a copied dispatcher or shadowed upstream module as plugin support. Credit reused code with pinned provenance and applicable licenses.

**Acceptance:** A clean upstream Verso checkout remains unchanged; smoke examples exercise actual supported document forms. Unimplemented adapters are documented as pending, not advertised as tested. Reviews can trace requirements to tests and find the inherited code's provenance.

## Latest corrections take precedence

The history contains exploration, not a frozen specification. In particular:

- V:7760 narrows typed-zero display to explicit source annotations/coercions; earlier suggestions do not authorize inferred subscripts.
- P:5749–5781 and V:3196 supersede the earlier P:4241 serif suggestion for literal field/Lean names: later requests prefer sans-serif, nonbold, blue.
- P:9915 replaces “All hold”; P:10283's bold correction concerns connectors, not all definition titles.
- P:10892 moves description before Lean/LaTeX metadata, superseding the earlier title → metadata → description sketch.
- P:9390 explicitly permits keeping the side-length `square_rho` convention; matching a paper's symbols is not absolute.
- N:4798 permits mathematically justified reformulation beyond definitional equality. It does not authorize the renderer to silently change source semantics.
- Isolated source-edit approvals in historical tasks are requirements evidence, not authorization to modify the concurrently edited AnalysisDefs or LiveVerso trees during this new repository task.

A requirement may naturally split into a semantic invariant, a style default and an author choice. Preserve that distinction when implementing acceptance tests: source fidelity and binder identity are invariants; exact blue shades and page margins are not mathematical truth.
