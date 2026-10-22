# Maintained benchmarks

These opt-in measurements use the current LeanPrint modules and existing pinned
dependencies. They write reports under ignored `output/`; they are not part of
the default build or the historical acceptance numbers.

From the repository root, `python3 scripts/build.py
benchmarks/performance/DeclarationPhases.lean` captures real large declaration
packets, then `node benchmarks/performance/measure_declaration_phases.mjs` measures browser
projection. `ExtractionProfile.lean` and its Python reporters inspect selected
compiler stages. `python3 scripts/build.py
tests/performance/PacketEquivalenceTests.lean` checks the packet comparison
used by profiling.

The original feasibility sources and their measured output hashes are preserved
on the [archive branch](https://github.com/jaumededios/LeanPrint/tree/codex/feasibility-experiments).
The historical measurements remain in
[`docs/reviews/EXTRACTION_PERFORMANCE.md`](../docs/reviews/EXTRACTION_PERFORMANCE.md).

`browser_performance.mjs` measures already-exported plans in fresh and warm
browser contexts. `navier_end_to_visible.mjs` measures one complete source-export
through visible-browser observation. These have different timing boundaries;
neither replaces correctness or visual regression checks. Browser tools use
`PLAYWRIGHT_MODULE` when Playwright is installed outside this package.

`native_core.py` runs the Lean probes with existing native core libraries.
`report_extraction_profile.py` summarizes stage and cumulative profiler data;
`report_trace_profile.py` summarizes nested Firefox profiler traces.
`ComparePackets.lean` checks saved packet equality modulo generated identities;
its independent tests live in `tests/performance/PacketEquivalenceTests.lean`.
