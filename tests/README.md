# Regression tests

Run `python3 scripts/validate.py --suite all` from the repository root, or use
`--list` and the focused suites described in [CONTRIBUTING.md](../CONTRIBUTING.md). Public examples
live in [examples/](../examples/); measured performance workloads live in
[benchmarks/](../benchmarks/).

| Location | Responsibility |
| --- | --- |
| Root Lean fixtures | Core contracts, structure planning and independent held-out declarations |
| `compiler/` | Extraction, source provenance, declaration selection and notation scope |
| `presentation/` | Mathematical notation, binder restrictions, logical flow and readable composition |
| `profiles/` | Imported/scoped rule registration, priorities and snapshot isolation |
| `printer_structure/` | Structural printer output and independent source-to-plan checks |
| `contract/` | Versioned valid/malformed packets and native/browser agreement |
| `browser/`, `native/` | Real Chromium component and native Verso host checks |
| `test_*.py` | Acceptance, reference-renderer and physical PDF regressions |
| `fidelity/` | Kernel equality and source-fidelity checks |
| `performance/` | Correctness of benchmark comparison tools, not timing workloads |
| `fixtures/` | Small independently specified or source-pinned inputs for focused tests |
| `support/` | Shared test fixtures, acceptance gates and the corpus-only AnalysisDefs profile |
| `reference/` | Independent Python rendering oracle; no installed package or CLI |
| `corpus/` | Frozen pre-port sources, outputs, licenses and explicit migration companions |

The corpus manifest pins captured bytes. Historical tests and licenses under
`corpus/` are evidence, even when an old fixture needs a separately reviewed
adaptation to execute today. Preserve the frozen original; put explicit changes
under `corpus/adaptations/` or the migration harness. Never regenerate expected
mathematics from current output merely to make a test pass.

Shared Python helpers belong in `support/`; test modules do not import other
test modules. Lean import-isolation fixtures intentionally use separate modules.
Regression tests can compile public examples, but examples should remain ordinary
annotated Lean sources with no assertion runner or output plumbing required.
