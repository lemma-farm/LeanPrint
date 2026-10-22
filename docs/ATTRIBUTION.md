# Attribution and provenance

LeanPrint combines a new typed presentation/planning layer with inherited extraction and mathematical presentation code. It is not a wholly new implementation of every component. Existing source authors retain their copyrights; the root [LICENSE](../LICENSE) does not relicense third-party material. This record distinguishes copied/adapted material, external dependencies and conceptual inspiration.

## Copied and adapted source

| Material here | Source and credit | License and provenance |
| --- | --- | --- |
| `vendor/LeanTeX/{Basic,Defs,LatexChar,MkAppN,RuleSyntax,Builtins}.lean` | [LeanTeX](https://github.com/kmill/LeanTeX), Kyle Miller and contributors; inherited through AnalysisDefs' vendored copy | Apache-2.0; [retained license](../vendor/LICENSE), [upstream revision and modification record](../vendor/UPSTREAM.md). Base commit `d66db4582b6cb4d9fa0b6309168103a248a5fd46`; local adaptations are not represented as unchanged upstream code. |
| `LeanPrint/{Registry,Source,Notation,Export,Records,Sections,Unpack}.lean`, inherited logical decoration in `LeanPrint/Bridge/LegacyDocument.lean`, and mathematical profiles under `packages/mathlib/` and `tests/support/analysisdefs/` | [AnalysisDefs](https://github.com/jaumededios/AnalysisDefs), its `tools/leanprint` renderer and contributors | Apache-2.0 collection source; [retained AnalysisDefs license](../tests/corpus/licenses/analysisdefs/LICENSE) and [notice](../tests/corpus/licenses/analysisdefs/NOTICE.md). Source files are copied/adapted and reorganized; they are not an independent clean-room reimplementation. |
| Source fixtures, saved outputs and legacy tests in `tests/corpus/` | AnalysisDefs and LiveVerso, including their separately attributed mathematical source adaptations | [Capture manifest](../tests/corpus/manifest.json), retained source headers, [license directory](../tests/corpus/licenses/) and `tests/corpus/projects/analysisdefs/library.json` / `catalog.json` record provenance. Original source-specific licenses remain applicable. |
| `examples/papers/{CKN,CoarseDeGiorgi}.lean` | Standalone mathematical documents adapted from AnalysisDefs; CKN retains Scott Armstrong and Vlad Vicol's attribution, and CDG records its upstream challenge comparator | [Example provenance and modifications](../examples/papers/README.md#origins), retained headers, and the AnalysisDefs source-specific licenses linked above. Neither example imports the AnalysisDefs library. |
| `tests/reference/render_tex.py` | Adapted typography, layout macros and page-flow ideas from AnalysisDefs `tools/leanprint/document.py` (`PREAMBLE`, `Document.tree/context/field/declaration`) and `layouts.py` (`SCOPED`, `BODY_LOGIC`) | Apache-2.0 inherited source. This is an adaptation of selected layout machinery, not a literal copy of the entire dispatcher. |
| `packages/verso/LeanPrintVerso/{TeXBody,Prose}.lean` and `Examples/Article.lean` (formerly `RenderTeX.lean`) | Native Lean/Verso TeX projection reuses and adapts AnalysisDefs `tools/leanprint/document.py` TeX preamble and `tools/leanprint/layouts.py` `SCOPED`/`BODY_LOGIC` macros. In particular, measured keep/page-flow blocks, compact-row thresholds, margin rows, nested `mdframed`/list scope splitting, and the deeper frame/list setup derive from those paths; the typed traversal and `Verso.Output.TeX` construction are new. The PDF restoration also follows the frozen prose cleanup, identifier breaking, compact-field and continuation-heading behavior; editorial selection now lives in the shared core rather than being inferred by the PDF backend. The local source working-tree hashes observed on 2026-10-14 were `f1783edeb2b525cf7d238e58db64c843c089d2a8eee1e2795f3367374232e82b` (`document.py`) and `a6697b0d234635a8387f15327391cd2fdc0439ddcd781921b608995191800f41` (`layouts.py`). | Apache-2.0 inherited source; [retained AnalysisDefs license](../tests/corpus/licenses/analysisdefs/LICENSE) and [notice](../tests/corpus/licenses/analysisdefs/NOTICE.md). The source checkout was dirty, so its HEAD alone does not identify these bytes. |
| `web/render.ts` | Structural HTML/CSS conventions and escaping adapted from LiveVerso `src/leanprintLayout.ts` and `media/preview.css`; legacy semantic inference fallback is excluded | Apache-2.0; retained LiveVerso license and notice below. |
| LiveVerso reference artifacts and tests | LiveVerso contributors; the locally available repository is `/home/jaume/Projects/Research/ChatGPT/LiveVerso` and has no configured `origin` remote at capture time | Apache-2.0; [license](../tests/corpus/licenses/liveverso/LICENSE) and [original notice](../tests/corpus/licenses/liveverso/NOTICE). No public repository URL is invented here. |

The baseline is explicitly a **non-atomic dirty-working-tree byte snapshot**. Git HEAD identifies each source checkout's committed baseline, not the bytes of its concurrent uncommitted edits. Use the manifest's per-file SHA-256 values to identify the captured corpus. Do not claim a copied working-tree file is reproduced by its HEAD commit alone.

The corpus preserves the AnalysisDefs `LICENSES/` texts under `tests/corpus/licenses/analysisdefs/LICENSES/`, including the OpenAI NavierStokesAndEuler and CoarseDeGiorgi source licenses. Source adaptations can contain intentionally omitted proofs (`sorry`); rendered statements are not a claim that LeanPrint proves the underlying mathematical results. The inherited AnalysisDefs notice documents its own transformations and literature provenance.

The new typed model/planner, migration adapters and consumers are reviewed in this repository's history and acceptance evidence. Shared layout concepts and observed legacy behavior may derive from the inherited printer even when implementation is rewritten. Exact source reuse is credited above; additional copied code must be added to this inventory with its license and provenance.

## External dependencies

Lean's elaborator, expression representation, source ranges and metadata APIs supply the semantic context. Mathlib supplies mathematical definitions and instances to the optional mathematical profile. Verso supplies document genres, native math/source nodes and public extension registration. Their implementations remain external dependencies; using their APIs is not authorship of those systems. The browser runtime and standalone HTML consumer embed KaTeX implementation and/or CSS/font assets from the selected installed KaTeX package. These are third-party MIT-licensed assets, not newly authored LeanPrint code. `web/katex-notice.ts` reads that installation’s complete `LICENSE`; `scripts/build_browser_runtime.mjs` preserves it as the generated bundle’s leading banner, and `web/render-cli.ts` embeds it as an HTML comment. Keep these notices when distributing generated artifacts. The runtime bundle is generated and Git-ignored; KaTeX remains an external package dependency.

Extraction profiling uses Lean's native profiling and trace facilities. Applied
binder classification reuses Lean's `getFunInfoNArgs` cache; the implementation
and semantics of that cache belong to Lean. The request-local name index and
profiling experiment/report code are LeanPrint additions, not upstream LeanTeX
features.

Preserve the dependency projects' own licenses and notices when distributing their source or artifacts. LeanPrint's external Verso adapters do not imply that Verso maintainers have approved this design or that a contribution has been merged upstream.

## Conceptual inspiration, not copied implementation

The following projects inform design questions. Listing them credits ideas and prior art; it does not claim their authors contributed to or endorse LeanPrint. Except for LeanTeX and the explicitly identified inherited files above, this list is not an inventory of vendored code.

- [ProofWidgets4 expression presentation](https://github.com/leanprover-community/ProofWidgets4/blob/main/ProofWidgets/Presentation/Expr.lean): structured expression presentation and interaction.
- [LeanArchitect](https://github.com/hanwenzhu/LeanArchitect): declaration/document architecture and export organization.
- [Informath](https://github.com/GrammaticalFramework/informath): structured mathematical language and grammar-based rendering.
- [Isabelle document preparation](https://isabelle.in.tum.de/dist/library/Doc/Isar_Ref/Document_Preparation.html): document-oriented theorem-prover workflows.
- [Alectryon](https://github.com/cpitclaudel/alectryon): literate proof documents and interactive rendering.
- [Lean proof videos](https://github.com/Enmendurana/lean-proof-videos): animation-oriented proof-state presentation as an adjacent output use case; no animation feature is implied here.
- [sTeX](https://github.com/slatex/sTeX): semantic mathematical document markup.
- [leanblueprint](https://github.com/PatrickMassot/leanblueprint) and [verso-blueprint](https://github.com/leanprover/verso-blueprint): mathematical exposition workflows and lessons about document integration boundaries.
- [LeanTeX-mathlib](https://github.com/kmill/LeanTeX-mathlib): related mathematical presentation rules; any future copied rule needs a separate provenance entry rather than being covered by this inspiration acknowledgement.

See the specification's inspiration analysis for architectural comparisons. This file records attribution, not claims of compatibility, feature parity or upstream endorsement.

## Updating this record

For a new copied or adapted file, record its original project/path, immutable revision or captured content hash, license, retained notice and substantive modifications. Preserve original headers. For a conceptual influence without source reuse, add it to the inspiration section and say what design question it informs. Do not infer contributor names or copyright ownership from project branding.
