# LeanPrint

LeanPrint turns elaborated Lean mathematics into a shared presentation plan for Verso documents, TeX/PDF, and interactive mathematical views. It is the shared library used by independent hosts, not an editor or website framework. Start with the [host integration guide](docs/HOST_INTEGRATION.md). [Validation results](docs/VALIDATION.md) distinguish the original publication baseline from the subsequent host API and correctness checks.

## Architecture

The Lean compiler retains mathematical dependencies, binder identities, explicit author annotations, and source provenance. A shared planner chooses mathematical grouping and scope. Consumers render this plan without reconstructing mathematics from TeX or independently interpreting Lean expressions.

Production TeX uses **Verso's native TeX representation and public adapters**: the optional package uses `Verso.Output.TeX` and genre extension callbacks. Ordinary document structure belongs to Verso; LeanPrint adds mathematical presentation. The standalone PDF example assembles an article around the same native TeX body; it does not run the full Manual document pipeline. There are no upstream Verso modifications. The core has no Verso or Mathlib dependency. Python implementations serve as optional reference renderers and validation tools.

LiveVerso owns the editor's persistent Lean sessions and incremental updates. A separate visual-paper plugin owns the reader experience. Both consume LeanPrint's declaration compiler and rendering components, with their own navigation bindings. The [PDF example](examples/pdf/README.md) is another consumer: the Verso adapter is supported library code, while the article template and LuaLaTeX command are a maintained example and regression target.

| Component | Responsibility |
| --- | --- |
| `LeanPrint/Core` | Typed documents, source evidence, validation, shared planning |
| `LeanPrint` compiler modules | Expression extraction, author annotations, scoped profiles and document selection |
| `vendor/LeanTeX` | Attributed expression-printing machinery and structured mathematical fragments |
| `packages/mathlib` | Reusable mathematical presentation rules |
| `packages/analysisdefs` | Downstream AnalysisDefs vocabulary and conventions |
| `packages/verso` | Public Manual and Blog adapters, generic genre projection, native TeX output |
| `packages/slides` | Optional Verso Slides adapter |
| `packages/proofwidgets` | Optional expression presenter |
| `web` | Strict plan decoder, pure renderer and optional per-occurrence browser mounts; reference live adapters |
| `python`, `tests`, `scripts`, `benchmarks` | Reference implementations, regression checks and measurements |

Supported behavior is established per adapter and test; a generic genre projection is not a claim that every host feature is implemented. See [extension APIs](docs/EXTENDING.md) and [architecture decisions](docs/decisions/0001-shared-semantics-external-adapters.md).

Import `LeanPrint.Compiler` for in-process `compileDeclaration`, `compileDeclarations`, and captured selection APIs. The browser package exposes `@leanprint/render` for pure projection/validation and `@leanprint/render/mount` for `mountDeclaration`. Hosts own occurrence IDs, revisions, caching and asynchronous freshness; no LeanPrint editor server is required.

## Build and validation

Read the [published PDF examples](https://github.com/lemma-farm/LeanPrint/releases/tag/examples-2026-10-22)
without installing Lean or LaTeX:

| Example | PDF | Lean source |
| --- | --- | --- |
| Coarse De Giorgi (21 pages) | [Download](https://github.com/lemma-farm/LeanPrint/releases/download/examples-2026-10-22/CoarseDeGiorgi.pdf) | [Source](examples/papers/CoarseDeGiorgi.lean) |
| Hölder seminorm (1 page) | [Download](https://github.com/lemma-farm/LeanPrint/releases/download/examples-2026-10-22/holder-seminorm.pdf) | [Source](tests/review/HolderExtremum.lean) |
| Standalone CKN (6 pages) | [Download](https://github.com/lemma-farm/LeanPrint/releases/download/examples-2026-10-22/CKN.pdf) | [Source](examples/papers/CKN.lean) |

These are checked snapshots; the release records their exact source revisions.
CKN is a standalone three-dimensional formulation with three intentional
`sorry` proofs; the PDF presents its definitions and theorem statements. Repository access is required
while the repository is private.

For complete, annotated documents, start with the
[CKN and Coarse De Giorgi examples](examples/papers/README.md). They need only
LeanPrint and Mathlib, with no AnalysisDefs library access. The
[small PDF host example](examples/pdf/README.md) shows how to embed the renderer.

Install the toolchain in `lean-toolchain`, then build the independent Lean package:

```sh
lake build
```

Mathematical profiles and host adapters have separate Lake packages. The [installation guide](docs/INSTALL.md) describes dependencies, the native Verso command and optional reference tooling. The browser uses KaTeX; PDF generation requires LuaLaTeX and the fonts/packages listed in the guide. Python and Playwright are validation dependencies.

To build a PDF from a Lean file:

```sh
leanprint path/to/File.lean
```

The command finds the enclosing Lake project, uses its dependencies and source
annotations, and writes `File.pdf` beside the source. Use `-o other.pdf` to choose
the destination. No driver file, export command, target registry or metadata file
is needed. The source project must use the current LeanPrint compiler dependency;
LuaLaTeX must be installed. Lean errors stop the build and leave the previous PDF
untouched. Intermediate files are temporary.

Build and install the command once:

```sh
cd packages/verso
lake update
lake build leanprint
mkdir -p ~/.local/bin
cp .lake/build/bin/leanprint ~/.local/bin/leanprint
```

Native PDF provides declaration anchors; term-level navigation is currently available through browser/Manual host bindings. Full upstream Blueprint and an incremental editor UI are outside the tested capabilities. The recorded Navier publication baseline produced a 293.5 MB plan; see the measured performance before treating full-document regeneration as interactive.

From the repository root, the migration harness can reuse already-built dependencies without changing their source projects:

```sh
export LEANPRINT_MATHLIB_PROJECT=/path/to/mathlib/consumer
export LEANPRINT_VERSO_PROJECT=/path/to/verso/consumer
python3 scripts/build.py LeanPrint.Compile
python3 scripts/capture_baseline.py --verify
python3 scripts/run_corpus.py
python3 scripts/validate.py --quick
```

Use the same pinned Lean toolchain in these dependency projects. The harness compiles LeanPrint's own sources and excludes the old projects' compiler artifacts. It is a migration/testing convenience, not a second package manager. Full validation additionally requires freshly generated target artifacts, browser and PDF inspection, and the complete evidence matrix; missing evidence is reported as blocked.

## Design and evidence

- [Specification](docs/SPECIFICATION.md): contracts, boundaries, authoring and host integration.
- [Feedback requirements](docs/FEEDBACK.md): prior user feedback translated into design obligations.
- [Inspirations](docs/INSPIRATIONS.md): existing projects and concrete reuse opportunities.
- [Validation status](docs/VALIDATION.md) and [archived publication evidence](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/reviews/FINAL_VALIDATION.json): measured results, source/artifact hashes and limitations.
- [Historical PDF presentation restoration](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/reviews/PDF_PRESENTATION.md): baseline comparison, shared editorial selection, physical layout and configuration.
- [Extraction performance](docs/reviews/EXTRACTION_PERFORMANCE.md): measured compiler bottlenecks, optimizations and reproducible profiling.
- [Acceptance](docs/ACCEPTANCE.md) and [frozen baseline](docs/BASELINE.md): measurable objectives and corpus provenance.
- Archived [Astra review](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/reviews/INITIAL_ARCHITECTURE.md) and [Sol review](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/reviews/SOL_REVIEW.md): independent findings and dispositions.
- [Attribution](docs/ATTRIBUTION.md), [NOTICE](NOTICE), and [contributing](CONTRIBUTING.md): origins, licensing and extension policy.

The AnalysisDefs and LiveVerso workspaces are source evidence, not modified dependencies of this refactor. Captured fixtures retain their original bytes and licenses; intentional behavior corrections require separately documented expectations.
