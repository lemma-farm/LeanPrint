# Contributing

Read [AGENTS.md](AGENTS.md), [the feedback ledger](docs/FEEDBACK.md), and [the extension guide](docs/EXTENDING.md) before changing a presentation rule. A successful Lean build is necessary for Lean changes, but it does not establish mathematical fidelity or readable output.

## Choose the owner of a change

- `LeanPrint/Core/` owns typed presentation data and shared planning. It must not depend on Mathlib, Verso, Python or editor transport.
- `LeanPrint/Registry.lean`, `Source.lean`, `Notation.lean` and `Export.lean` contain the inherited Lean extraction/registration layer. `LeanPrint/Bridge/` is the migration boundary; new public semantic features should not depend on raw legacy JSON shapes.
- `packages/mathlib/` owns mathematical conventions reusable outside a particular paper. `packages/analysisdefs/` owns AnalysisDefs vocabulary. Keep paper-specific notation with its paper's source.
- `packages/verso/` owns external Verso adapters. Use registered extension points; do not copy dispatchers, shadow Verso modules, or patch upstream.
- Output consumers own geometry, escaping and markup. They must consume shared logical decisions, not recognize Lean constants or reconstruct omitted mathematical meaning.

## Build without copying dependency trees

The root `lean-toolchain` pins the Lean version. `lake build` builds the root package; profile/adaptor validation uses `scripts/build.py` with already built compatible dependency packages. Inspect available options with:

```sh
python3 scripts/build.py --help
```

For example, after configuring compatible dependency checkouts:

```sh
export LEANPRINT_MATHLIB_PROJECT=/path/to/AnalysisDefs
export LEANPRINT_VERSO_PROJECT=/path/to/LiveVerso/backend
python3 scripts/build.py LeanPrint.Core.Plan LeanPrint.Registry
```

The script compiles this repository's sources into `.local/build/lib/lean` and reads existing external package artifacts. It intentionally excludes the external project's own legacy printer build. Do not run concurrent builds against the same output tree. Do not copy `.lake`, `.git`, `node_modules` or build outputs into validation checkouts. Temporary source-only experiments need cleanup; check free space before large generated artifacts.

## Evidence expected with a change

State the user-visible problem and the abstraction that fixes it. Link the applicable `FB-*` requirements. Explain any trusted notation, source rewrite, or remaining limitation.

For changes to mathematical rules, include an independently specified expected example and a negative case: a different measure, an unrelated norm, a shadowed variable, a reversed quantifier, or another nonmatching instance. Show why the rule must not apply there. Never bless all new snapshots merely because they were generated successfully.

For shared grouping or planner changes, compare consumed logical plans across consumers and preserve original binders/fields alongside the presentation. For layout changes, inspect actual browser/PDF output at meaningful widths; no clipping, missing conditions, misleading parentheses or stale formulas. For performance work, report startup and end-to-visible timing separately from isolated export timings, with fixture hashes and failures.

Run `python3 scripts/validate.py --quick` for architecture/corpus checks and `python3 scripts/validate.py --full` for the current full acceptance gates, including generated targets, CLI checks and recorded visual inspections. Missing prerequisites are reported as blocked. Quick success does not imply full acceptance; a test that is missing, skipped or failing is not evidence of success.

## Keep the default branch focused

The historical feasibility prototypes and superseded audit reports are preserved
on [codex/feasibility-experiments](https://github.com/jaumededios/LeanPrint/tree/codex/feasibility-experiments).
New experiments belong on a separate branch. Promote a result only after identifying
its production consumer, maintained regression test, or reproducible benchmark.
Fixtures belong in `tests/`, optional measurements in `benchmarks/`, and generated
reports in ignored `output/`. Reuse the shared build harness instead of adding
another compiler driver. Frozen corpus inputs are versioned test dependencies,
including files whose historical paths contain `output/`; never confuse them with
regenerable build output.

## Fixtures and licensing

Corpus captures are evidence, not canonical expectations. `tests/corpus/manifest.json` records a non-atomic snapshot of dirty source trees; a source repository HEAD alone cannot identify those bytes. Preserve checksums, original source headers, applicable licenses and any `sorry` markers. Do not overwrite captured sources to make tests pass.

Record copied/adapted code in [ATTRIBUTION.md](docs/ATTRIBUTION.md), including its source path, revision or content hash, license and substantive changes. Conceptual inspiration is a separate category. Retain upstream notices and avoid claiming endorsement or unverified contributors.

## Review boundaries

Request independent review for changes affecting fidelity, binder identity, source provenance, scope resolution or package architecture. A reviewer should examine actual rules and counterexamples, not only passing snapshots. Reviewers should distinguish authored Lean source from Lean pretty-printer output and verify that an apparent simplification has a reason beyond typography.
