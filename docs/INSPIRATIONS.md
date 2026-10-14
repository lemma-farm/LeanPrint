# Inspirations and reuse decisions

Research date: 14 October 2026. These are primary-source architectural precedents, not endorsements or claims of drop-in compatibility. The initial survey inspected documentation and selected implementation files; it did not build every project against LeanPrint's toolchain. Actual copied code and license obligations are tracked in the attribution documentation and vendor provenance, separately from this design survey.

## Closest foundations

| Project / primary source | Relevant mechanism | LeanPrint decision |
| --- | --- | --- |
| [Kyle Miller's LeanTeX](https://github.com/kmill/LeanTeX), [printer](https://github.com/kmill/LeanTeX/blob/main/LeanTeX/Basic.lean), [representation](https://github.com/kmill/LeanTeX/blob/main/LeanTeX/Defs.lean) | Extensible expression printers; precedence, binding powers, scripts and expression-size information | Reuse the inherited expression-printing foundation with preserved license/provenance. Surround its mathematical leaves with typed structure and origins; do not reparse TeX into semantics. |
| [LeanTeX-mathlib](https://github.com/kmill/LeanTeX-mathlib), [rules](https://github.com/kmill/LeanTeX-mathlib/blob/main/LeanTeXMathlib/Basic.lean) | Mathematical rules separate from the core | Adopt the package split. Review rules individually for measures, domains and mathematical conventions; no blanket fidelity claim. The inspected toolchain was older than LeanPrint's. |
| [ProofWidgets expression presentations](https://github.com/leanprover-community/ProofWidgets4/blob/main/ProofWidgets/Presentation/Expr.lean) | Registered presenters consume a Lean expression in context and produce interactive HTML | Optional editor adapter; live RPC references remain outside portable artifacts. Avoid building a competing editor presentation framework. |
| [LeanArchitect](https://github.com/hanwenzhu/LeanArchitect), [nodes](https://github.com/hanwenzhu/LeanArchitect/blob/main/Architect/Basic.lean), [export](https://github.com/hanwenzhu/LeanArchitect/blob/main/Architect/Output.lean) | Declaration-attached authored exposition, statement/proof dependencies, labels and source metadata | Separate declaration identity, exposition and document occurrence. Authored TeX attached to checked Lean is not itself a checked translation. No source copied merely because its model is useful. |
| [leanblueprint](https://github.com/PatrickMassot/leanblueprint) | LaTeX/plasTeX documents organized around formalization references and dependency graphs | Reuse existing document conventions and integration possibilities; not a replacement expression printer. |
| [Verso Blueprint](https://github.com/leanprover/verso-blueprint), [design rationale](https://github.com/leanprover/verso-blueprint/blob/v4.35.0/doc/DESIGN_RATIONALE.md) | Mathematical document nodes, environment/traversal/rendering separation, references and fragment presentation | External adapter target. Its useful abstractions do not justify adopting all orchestration decisions. |

Verso Blueprint's [documented Manual hook limitation](https://github.com/leanprover/verso-blueprint/blob/v4.35.0/doc/roadmap/cards/UPC-0002-manual-html-extension-hooks/README.md) is a specific caution: a copied upstream dispatcher carries maintenance coupling even when upstream source is not directly edited. LeanPrint prohibits that workaround. Pending upstream hooks or draft live-document APIs cannot be prerequisites for our required behavior.

## Mathematical language and checked authoring

[Informath](https://github.com/GrammaticalFramework/informath) separates mathematical representations from language-specific realization. Its [MathCore grammar](https://github.com/GrammaticalFramework/informath/blob/main/grammars/MathCore.gf) motivates explicit introduction, assumption, definition and conclusion structure instead of concatenated prose/TeX strings. Its [Lean grammar](https://github.com/GrammaticalFramework/informath/blob/main/src/typetheory/Lean.bnf) is deliberately limited; support for a Lean input subset is not arbitrary Mathlib extraction. LeanPrint adopts the intermediate-structure lesson, not a new GF/Dedukti dependency or a promise of multilingual prose.

[Isabelle's document antiquotations](https://isabelle.in.tum.de/dist/library/Doc/Isar_Ref/Document_Preparation.html) provide a strong authoring precedent: informal prose embeds checked formal objects interpreted in context. LeanPrint's small statement/expression/reference insertions follow this contract. The inserted formal object and surrounding authored explanation retain distinct provenance. Checking a reference does not certify prose equivalence.

[sTeX](https://github.com/slatex/sTeX) preserves mathematical semantic markup through PDF/HTML publication. LeanPrint borrows the principle that meaning and references should survive until the final output boundary. It does not adopt a second full document system beside Verso.

## Extraction, publication and interaction

[Alectryon](https://github.com/cpitclaudel/alectryon), including its [Lean driver](https://github.com/cpitclaudel/alectryon/blob/main/alectryon/lean4.py), separates proof-assistant observations from publication. That supports our immutable versioned artifact boundary. [LeanInk](https://github.com/leanprover/LeanInk), the Lean extraction component, was archived with an older toolchain when inspected, so this is an architectural precedent rather than an adopted dependency. Annotated code publication also differs from textbook mathematical expression rendering.

[lean-proof-videos](https://github.com/Enmendurana/lean-proof-videos) separates observations, semantic changes, presentation planning and rendering. Its [expression state model](https://github.com/Enmendurana/lean-proof-videos/blob/main/proof_video/proof/state.py) distinguishes occurrence identities, paths, fingerprints and rendered spans. This motivates LeanPrint's identity/provenance model: identical printed strings do not establish identical expressions. Animation and proof-transition reconstruction are outside the initial scope, and inspecting its architecture does not verify all of its correctness claims.

[Paperproof](https://github.com/Paper-Proof/paperproof) offers useful proof-navigation and progressive-disclosure ideas. Its inspected [LaTeX conversion path](https://github.com/Paper-Proof/paperproof/blob/main/app/src/services/convertToLatex.ts) calls an LLM service. LeanPrint does not use that mechanism for canonical mathematical output: elaborated expressions and explicit rules remain the deterministic input. Optional future generated explanations would be separately identified authored/generated assistance.

## Smaller projects and naming collisions

“LeanTeX” refers to several unrelated projects. Keep them distinct in documentation and credit.

| Project | Useful idea | Scope limit |
| --- | --- | --- |
| [kiranandcode/LeanTeX](https://github.com/kiranandcode/LeanTeX) | Lean-authored LaTeX/Beamer, named presentation steps, package registration | An alternative slide/document model, overlapping with Verso Slides |
| [rgrossharv/LeanTeX](https://github.com/rgrossharv/LeanTeX) | Lean diagnostics/infoview material in LaTeX, source mapping and shared snippet contexts | Code/diagnostic inclusion rather than our shared mathematical compiler; inspected README reported build issues |
| [RepLeanTeX](https://github.com/m4lvin/RepLeanTeX) | Persistent Lean REPL during LaTeX compilation | Proof-of-concept integration; demonstrated axiom dependencies do not establish expression-printer coverage |
| [lmesh91/LeanTeX](https://github.com/lmesh91/LeanTeX) | Intermediate representations for proof-term explanation | Experimental restricted propositional proof input |
| [lean2tex](https://github.com/gzakhour/lean2tex) | Simple literate Lean/TeX authoring conventions | Source processing is not semantic expression rendering |

## Resulting choices

1. Retain proven expression printing; strengthen its typed context, provenance and reusable profile boundaries.
2. Use one mathematical interpretation and shared plan; preserve geometry freedom in emitters.
3. Make checked insertions small enough for every supported host genre.
4. Keep immutable publication data separate from live session/snapshot envelopes.
5. Treat source visibility, identity and selected/omitted inventories as first-class behavior.
6. Integrate with existing document and editor systems through public APIs, while documenting actual tested capabilities.
7. Preserve exact reuse attribution; conceptual inspiration does not imply copied implementation, compatibility, endorsement or affiliation.

The specification is [SPECIFICATION.md](SPECIFICATION.md); the independently reviewable completion gates are [ACCEPTANCE.md](ACCEPTANCE.md).

## Dependency constraint

The user subsequently required an absolute minimum of incidental dependencies and Lean implementations wherever reasonable. None of the architectural inspirations above implies adopting another toolchain. The production compiler/planner and CLI belong in Lean, with TeX emission through Verso’s native AST/public callbacks in the optional adapter package; Python may serve interim work and testing. Browser JavaScript/KaTeX and an external TeX engine serve necessary host/typesetting boundaries. Mathlib, Verso genres and ProofWidgets remain optional integration packages. See [ADR 0002](decisions/0002-minimal-dependencies-lean-production.md).

## Future visual-paper publication

The user identified the [HCP visual companion](https://scottnarmstrong.github.io/hcp-visual-paper/) as a future output inspiration. Its dependency graph, reading panel, sourced summaries/proof steps, glossary and figures inform a separate Verso visual-paper plugin, outside LeanPrint, which consumes LeanPrint’s composable mathematical blocks. The [public repository](https://github.com/scottnarmstrong/hcp-visual-paper) contains the built site only; no available generator is assumed. [FUTURE_VISUAL_PAPERS.md](FUTURE_VISUAL_PAPERS.md) analyzes the ownership boundary, external evidence model and a bounded embedding compatibility experiment. This adds no current release gates or runtime dependencies.
