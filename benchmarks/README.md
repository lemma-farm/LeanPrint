# Maintained benchmarks

These opt-in measurements use the current LeanPrint modules and existing pinned
dependencies. They write reports under ignored `output/`; they are not part of
the default build or the historical acceptance numbers.

From the repository root, `python3 scripts/build.py
benchmarks/performance/DeclarationPhases.lean` captures real large declaration
packets, then `node scripts/measure_declaration_phases.mjs` measures browser
projection. `ExtractionProfile.lean` and its Python reporters inspect selected
compiler stages. `python3 scripts/build.py
tests/performance/PacketEquivalenceTests.lean` checks the packet comparison
used by profiling.

The original feasibility sources and their measured output hashes are preserved
on the [archive branch](https://github.com/jaumededios/LeanPrint/tree/codex/feasibility-experiments).
The historical measurements remain in
[`docs/reviews/EXTRACTION_PERFORMANCE.md`](../docs/reviews/EXTRACTION_PERFORMANCE.md).
