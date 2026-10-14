# Compatibility with a separate visual-paper Verso plugin

Status: architectural exploration requested by the user, 14 October 2026, incorporating the explicit ownership clarification. **LeanPrint will not produce visual papers. A separate Verso plugin owns that product and consumes LeanPrint to display mathematics.** This document describes compatibility with that plugin, not an expansion of LeanPrint release gates. No graph runtime, publication model, production dependency or new core field is authorized by this document.

## What the example demonstrates

The [visual companion to *Homogenization at a polynomial scale in high contrast*](https://scottnarmstrong.github.io/hcp-visual-paper/) combines a dependency map and reading panel, with search, navigation history, expandable sections, a main-results view and local dependency exploration. Its graph legend gives a mathematical interpretation to arrows rather than presenting a generic file/import graph. These are useful goals for the separate visual-paper plugin, which should reuse LeanPrint for its mathematical content.

The public [repository](https://github.com/scottnarmstrong/hcp-visual-paper) explicitly contains the **built site only**. We inspected deployed JavaScript and JSON at commit [`325b864bfba0a3cbb5ccd6e3e91dfe93ceb53436`](https://github.com/scottnarmstrong/hcp-visual-paper/tree/325b864bfba0a3cbb5ccd6e3e91dfe93ceb53436). References in comments to generation scripts or tests do not establish that those sources are available. This is a design precedent, not a proposed import of an available source generator. No implementation or assets were copied.

Its [published data](https://github.com/scottnarmstrong/hcp-visual-paper/blob/325b864bfba0a3cbb5ccd6e3e91dfe93ceb53436/data.json) separates internal/external nodes, edges, a curated proof skeleton, citations, notation and figures. The inspected artifact contains 106 internal nodes, 54 external nodes, 660 edges and 28 skeleton edges. Authored claims have source spans and hashes; formalization links pin repository, commit, file and declaration. Separate audit metadata and figure classifications are also present. These observed fields motivate provenance and editorial distinctions; their presence does not independently verify the underlying mathematics or audits.

The [reader implementation](https://github.com/scottnarmstrong/hcp-visual-paper/blob/325b864bfba0a3cbb5ccd6e3e91dfe93ceb53436/app.js) consumes already-rendered statements/proofs rather than regenerating mathematics in the browser. It distinguishes short summaries, proof ideas and proof steps. The [notation module](https://github.com/scottnarmstrong/hcp-visual-paper/blob/325b864bfba0a3cbb5ccd6e3e91dfe93ceb53436/notation.mjs) resolves notation to a definition or glossary explanation. The [graph module](https://github.com/scottnarmstrong/hcp-visual-paper/blob/325b864bfba0a3cbb5ccd6e3e91dfe93ceb53436/graphnav.mjs) projects a larger graph into selected/expanded views, while [reading-mode state](https://github.com/scottnarmstrong/hcp-visual-paper/blob/325b864bfba0a3cbb5ccd6e3e91dfe93ceb53436/readingmode.mjs) controls panel proportions and text size separately.

## Architectural recommendation

Keep LeanPrint’s mathematical compiler, plan and composable Verso blocks. The **separate visual-paper Verso plugin**, outside LeanPrint, owns its publication corpus, dependency graph, editorial items, proof steps, glossary explanations, figure systems and reading-panel experience. It consumes LeanPrint formula/declaration values without modifying their mathematics. Native Manual/PDF and Slides consume those same values independently. No whole-paper model is added to LeanPrint.

```mermaid
flowchart TD
  L[Lean expressions and declarations] --> M[LeanPrint mathematical plan]
  A[Authored native Verso content] --> P[Separate plugin: publication corpus]
  M --> P
  E[Source references and correspondence evidence] --> P
  P --> G[Curated graph projection]
  P --> R[Reading-panel projection]
  P --> T[Separate plugin: native Verso TeX / PDF projection]
  S[Reader session: selection, expansion, history] --> G
  S --> R
```

This boundary matters because a publication contains things that are not Lean declarations: introductory explanations, a theorem split into cases, background facts, paper citations, a schematic figure and several stages of one informal proof. Forcing each into `Core.Declaration` would make the mathematical compiler responsible for editorial work.

## Identities and relationships

Retain three identities:

1. **Formal declaration identity:** repository/module/declaration at a revision, with an expression occurrence or source range when applicable.
2. **Editorial item identity:** a theorem in the paper, definition, proof step, summary, citation, section or figure. It survives rearrangement and may exist without formalization.
3. **Display occurrence identity:** this item appearing in a panel, slide, excerpt or included section. Repeated occurrences share content identity but have distinct navigation targets and local presentation context.

The existing declaration-versus-`occurrenceKey` separation is the right foundation. Editorial IDs belong exclusively to the separate plugin. LeanPrint may carry opaque host reference targets through an adapter; it does not interpret editorial IDs. Do not repurpose printed theorem numbers or titles as identities; numbering is a traversal result.

The separate plugin should keep relationship kinds explicit. Formal statement dependencies, formal proof dependencies, paper citations, authored proof-use claims, explanatory prerequisites, section containment and formalization correspondences are different assertions. A reference appearing in prose does not prove proof dependence. A dependency extracted from a proof term does not establish that readers should study it first. A generic undifferentiated `uses` field would lose these distinctions.

Define edge direction once in the data contract. Rendering a prerequisite-to-result arrow must not silently reverse a source `uses` relationship. Section-level aggregation can introduce cycles even when a formal proof graph is acyclic; it is a view over evidence, not a theorem about dependency ordering.

## Many-to-many correspondence and evidence

One paper theorem may require several Lean lemmas. One Lean definition may support several notation entries and paragraphs. Represent that as correspondence records, not one optional `leanDecl` field on every editorial node.

A correspondence record in the separate plugin should state the editorial item, formal targets, relationship kind, pinned provenance and available evidence. Useful distinctions include “associated formalization”, “statement elaborates”, “proof checked at revision”, “correspondence reviewed” and “equivalence established”. Do not infer a verified badge for an informal summary because a linked declaration exists or compiles. Report proof placeholders, assumptions and revision boundaries according to actual evidence. Editorial audit status also remains separate from kernel checking.

Authored summaries and proof steps should be native Verso content with claim/source references. Source text, a human explanation, generated mathematical presentation and a schematic figure must remain distinguishable. A hash anchors evidence to specific bytes; it does not establish truth. When the referenced revision changes, correspondence/audit evidence can become stale without invalidating the unrelated mathematical rendering cache.

## Graph, notation and figures

The first graph should be a curated projection of publication items, optionally assisted by extracted formal dependencies. Rendering every reachable Lean constant would expose elaboration/library implementation details rather than explain a proof. A compressed edge should retain the path or underlying edge set it summarizes. Reading order and “main results” are editorial choices, not consequences of topological sorting.

Notation needs a scope-aware concept reference plus rendered occurrence identity. The same glyph can denote different objects, and one object can have several local spellings. Reuse LeanPrint’s captured notation context and navigation fragments to identify occurrences; a glossary entry supplies authored mathematical explanation and provenance. Do not infer meaning by searching TeX strings. Generic glossary definitions without formal targets remain useful and must be labeled honestly.

The separate plugin’s figure model should have an asset identity, caption, source/credit, accessible description and static fallback. Interactive demonstrations additionally state whether they are schematic, numerical or derived from checked data, plus parameters/reproducibility when relevant. A toy simulation is not a proof. Keep interaction controls in a small optional browser module; PDF uses a selected static image or diagram and explanatory caption through Verso’s native asset/TeX facilities.

## Reuse and dependency discipline

The separate plugin should prefer native Verso blocks for titles, prose, lists, links and figures, embedding LeanPrint’s formula/declaration blocks for mathematics. It may reuse Blueprint’s public semantic/reference APIs where they match its publication relationships. Genre selection and publication authoring belong to that plugin. LeanPrint neither copies the example’s raw HTML into a corpus model nor copies Verso dispatchers.

The example’s graph and figure dependencies are evidence of its implementation choices, not requirements for LeanPrint. Any graph/layout/figure runtime belongs entirely to the separate plugin and is absent from LeanPrint’s dependency graph. That plugin may initially prototype with native HTML/SVG and existing assets; choosing further dependencies is its own engineering decision. Python remains optional experimentation/testing for LeanPrint.

## Changes worth preserving now; work to defer

Preserve the current seams: separate semantic identity from display occurrence, keep provenance portable, expose mathematical rendering as a composable value, retain native Verso insertion APIs, and keep browser/session state outside durable plans. Do not add graph, proof-step, editorial-item or figure-system fields to LeanPrint’s schema. A demonstrated integration gap should be addressed with a narrowly scoped presentation/reference capability, not a whole-publication model.

A bounded compatibility experiment should embed **the same LeanPrint lemma** in a Manual page, a slide and a mock reading panel supplied by the separate plugin. Use one typed plan and captured notation context, with distinct display occurrences and host-owned navigation resolvers. Verify the same mathematical content/source provenance, scoped assets and useful native TeX fallback without adding a reading-panel-specific semantic branch. The separate plugin may independently test authored sketches, figures, graph edges and many-to-many correspondence; those are not LeanPrint fixtures or responsibilities.

That experiment tests whether LeanPrint’s public embedding contract is sufficient for an independently owned plugin. It does not decide whether LeanPrint should acquire publication features: the user has explicitly assigned those elsewhere. It is **not** a new prerequisite for finishing the current refactor.

## LeanPrint’s embedding contract

LeanPrint should expose composable formula and declaration blocks through public Verso APIs, backed by the existing typed mathematical plan. The host can inspect source/reference metadata and preserve declaration-time notation scope without reinterpreting Lean mathematics. Assets are declared through Verso’s public asset/package facilities.

Navigation resolution belongs to the host: a formal declaration or expression target can open an editor location, a Manual page or an editorial reading panel according to the host’s resolver/callback. LeanPrint supplies identity and provenance; it does not manufacture the graph, infer publication dependencies or choose which editorial item corresponds to a declaration. Unsupported interactions retain readable mathematical/source fallback.

The same declaration may have multiple host occurrences with different anchors/titles while sharing formal identity. Host configuration must not change mathematical scope or leak notation across occurrences. Adding a new host should require an adapter or resolver binding, never a new branch in the semantic compiler.

## Current navigation API required by the user

Definition/term clicks are explicitly deferred to the plugin or rendering host. LeanPrint supplies semantic declaration, local-binder or source targets with identity and context; each rendered instance receives optional `resolveLink(target)`, `onActivate(target)` and `onPreview(target)` bindings. A static host can supply ordinary URLs for native no-JavaScript links. The separate visual-paper plugin can instead map the same target to its editorial item and reading-panel action, including an unresolved result when no correspondence exists.

These bindings belong to each render instance, not a global singleton. LeanPrint does not hardcode routes, editor commands, reading-panel actions or editorial mappings, and it never discovers targets from matching TeX spelling. Two same-looking binders and two occurrences of one lemma remain distinguishable. This is a present LeanPrint embedding contract, not ownership of the external plugin’s graph or publication model.
