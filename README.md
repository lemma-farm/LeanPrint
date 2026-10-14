# LeanPrint

LeanPrint turns elaborated Lean mathematics into a shared presentation plan for Verso documents, TeX/PDF, and interactive mathematical views. The pinned implementation passes all 22 [acceptance gates](docs/ACCEPTANCE.md), including ten complete documents generated twice with byte-identical artifacts. [Validation results](docs/VALIDATION.md) record the tested scope, timings and limitations.

## Architecture

The Lean compiler retains mathematical dependencies, binder identities, explicit author annotations, and source provenance. A shared planner chooses mathematical grouping and scope. Consumers render this plan without reconstructing mathematics from TeX or independently interpreting Lean expressions.

Production TeX follows **Verso's native pipeline**: the optional Verso package uses `Verso.Output.TeX` and public genre extension callbacks. Ordinary document structure belongs to Verso; LeanPrint adds mathematical presentation. There are no upstream Verso modifications. The core has no Verso or Mathlib dependency. Python implementations serve as optional reference renderers and validation tools.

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
| `web` | Browser plan projection, navigation and versioned live transport |
| `python`, `experiments`, `tests`, `scripts` | Reference implementations, feasibility probes and validation |

Supported behavior is established per adapter and test; a generic genre projection is not a claim that every host feature is implemented. See [extension APIs](docs/EXTENDING.md) and [architecture decisions](docs/decisions/0001-shared-semantics-external-adapters.md).

## Build and validation

Install the toolchain in `lean-toolchain`, then build the independent Lean package:

```sh
lake build
```

Mathematical profiles and host adapters have separate Lake packages. The [installation guide](docs/INSTALL.md) describes dependencies and distinguishes the interim reference CLI from the native Verso production route. The browser uses KaTeX; PDF generation requires LuaLaTeX and the fonts/packages listed in the guide. Python and Playwright are validation dependencies.

To render the bundled plan with the native CLI:

```sh
cd packages/verso
lake update
lake build leanprint-tex
lake exe leanprint-tex render ../../experiments/core/sample-plan.json \
  --format pdf --output ../../output/sample.pdf --strict-layout
```

Native PDF provides declaration anchors; term-level navigation is currently available through browser/Manual host bindings. Full upstream Blueprint and an incremental editor UI are outside the tested capabilities. The large Navier benchmark currently produces a 293.5 MB plan; see the measured performance before treating full-document regeneration as interactive.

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
- [Validation status](docs/VALIDATION.md) and [portable evidence](docs/reviews/FINAL_VALIDATION.json): measured results, source/artifact hashes and limitations.
- [Acceptance](docs/ACCEPTANCE.md) and [frozen baseline](docs/BASELINE.md): measurable objectives and corpus provenance.
- [Astra review](docs/reviews/INITIAL_ARCHITECTURE.md) and [Sol review](docs/reviews/SOL_REVIEW.md): independent findings and dispositions.
- [Attribution](docs/ATTRIBUTION.md), [NOTICE](NOTICE), and [contributing](CONTRIBUTING.md): origins, licensing and extension policy.

The AnalysisDefs and LiveVerso workspaces are source evidence, not modified dependencies of this refactor. Captured fixtures retain their original bytes and licenses; intentional behavior corrections require separately documented expectations.
