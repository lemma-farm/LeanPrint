# LeanPrint

LeanPrint turns elaborated Lean mathematics into a shared presentation plan for Verso documents, TeX/PDF, and interactive mathematical views. This is an implementation under validation: the [acceptance contract](docs/ACCEPTANCE.md) records what must pass before a compatibility or completion claim.

## Architecture

The Lean compiler retains mathematical dependencies, binder identities, explicit author annotations, and source provenance. A shared planner chooses mathematical grouping and scope. Consumers render this plan without reconstructing mathematics from TeX or independently interpreting Lean expressions.

Production TeX follows **Verso's native pipeline**: the optional Verso package uses `Verso.Output.TeX` and public genre extension callbacks. Ordinary document structure belongs to Verso; LeanPrint adds mathematical presentation. There are no upstream Verso modifications. The core has no Verso or Mathlib dependency. Python implementations are experimental references and validation tools, not the intended production rendering dependency.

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

Mathematical profiles and host adapters have separate Lake packages. The [installation guide](docs/INSTALL.md) describes dependencies and distinguishes the interim reference CLI from the native Verso production route. The browser uses KaTeX; PDF generation requires a TeX installation. Python and Playwright are validation dependencies.

The migration harness can reuse already-built dependencies without changing their source projects:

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
- [Acceptance](docs/ACCEPTANCE.md) and [frozen baseline](docs/BASELINE.md): measurable objectives and corpus provenance.
- [Astra review](docs/reviews/INITIAL_ARCHITECTURE.md) and [Sol review](docs/reviews/SOL_REVIEW.md): independent findings and dispositions.
- [Attribution](docs/ATTRIBUTION.md), [NOTICE](NOTICE), and [contributing](CONTRIBUTING.md): origins, licensing and extension policy.

The AnalysisDefs and LiveVerso workspaces are source evidence, not modified dependencies of this refactor. Captured fixtures retain their original bytes and licenses; intentional behavior corrections require separately documented expectations.
