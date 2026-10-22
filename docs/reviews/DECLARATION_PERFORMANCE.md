# Large selected-declaration measurements

Three real declarations were selected because their blocks were the largest in
the recorded Navier–Stokes plan. These are fresh compiler packets, not truncated
whole-document JSON or synthetic formulas. All three use the same explicit
presentation vocabulary of 873 entries. The [raw record](DECLARATION_PERFORMANCE.json)
contains all samples, packet SHA-256 hashes, source hashes and runtime versions.

Times below are per-stage medians of three observations, in milliseconds.
Names in the columns are abbreviated from `NavierStokes`.

| Stage | FiniteResidual.Decomposition | FiniteCorrection.IsState | SignedMeanGain.NativeData |
| --- | ---: | ---: | ---: |
| Final packet bytes | 4,345,677 | 3,590,074 | 3,164,247 |
| Lean extraction | 1478.5 | 1177.2 | 663.3 |
| Planning and validation | 14.2 | 18.4 | 14.8 |
| JSON tree construction | 11.9 | 15.0 | 12.9 |
| JSON text serialization | 24.1 | 19.3 | 18.8 |
| Compiler total | 1527.9 | 1230.1 | 709.4 |
| Browser JSON parse | 9.1 | 7.5 | 6.7 |
| Browser contract validation | 7.1 | 6.6 | 6.7 |
| HTML projection excluding KaTeX | 5.9 | 6.1 | 2.2 |
| KaTeX | 24.4 | 33.6 | 16.9 |
| DOM preparation | 10.7 | 14.4 | 8.8 |
| DOM insertion and event binding | 5.3 | 7.8 | 3.9 |
| Forced layout | 26.6 | 39.5 | 22.1 |
| Font readiness and two-frame wait | 9.8 | 17.3 | 7.3 |
| Browser total | 97.0 | 134.0 | 74.5 |

Extraction dominates these observations. Planning and serialization are smaller
but measurable. Removing duplicate browser validation saves an extra traversal;
it does not make extraction or multi-megabyte transport disappear. The migration
should retain LiveVerso's persistent worker, dependency invalidation and
per-occurrence caches. Subsequent [extraction profiling and optimization](EXTRACTION_PERFORMANCE.md)
found repeated local-name printing to be a much larger cost than the legacy
bridge. That follow-up records compiler improvements; an evidence-separated
interactive wire contract remains future work. The numbers on this page are the
original baseline, not the optimized compiler's results.

## Method and limits

- `benchmarks/performance/DeclarationPhases.lean` imports the existing compiled
  owner and mathematical profile, captures a reusable presentation context, then
  calls `extractDocument`, `compileDocument`, `toJson` and `Json.compress` with
  monotonic timers between stages. Imports, owner build, context/request capture,
  startup, file writing and transport are excluded. Three samples run in one
  Lean process. This is not a cold-start or editor round-trip measurement.
- Repeated extraction allocates fresh local Lean binding IDs. Packets need not
  have identical bytes across samples; each sample records its byte count.
  Browser timings use the final packet for each case, whose hash is recorded.
  Those local IDs are scoped evidence, not cross-edit cache keys.
- `benchmarks/performance/measure_declaration_phases.mjs` uses actual checked projection,
  KaTeX and delegated navigation. It discards one warmup per packet, then parses,
  validates and renders each of three samples anew in a reused Chromium page.
  Fonts are embedded; viewport is 1200 × 900. CDP transfer of the input string
  is excluded. This stage harness uses an ordinary container; it does not time
  the full production mount's shadow-root/style management or LiveVerso UI.
- DOM preparation parses and imports the generated markup. Insertion replaces
  the prior subtree and installs bindings. Forced layout and font readiness /
  two animation frames are separate. The latter is a synchronization observation,
  not proof of the exact screen presentation time.
- KaTeX is included in projection in the raw record; the table separates it to
  avoid double counting. Medians are calculated independently, so summing table
  rows need not reproduce the median total. The shared machine was not reserved
  or CPU-isolated; three samples support diagnosis, not a latency SLA or tail
  distribution. No before/after speedup is claimed from this run.

## Reproduce

Use the existing pinned mathematical/build harness described in
[installation](../INSTALL.md) and [the review reproduction](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/reviews/HOST_INTEGRATION.md).
With the browser validation dependencies available:

```sh
python3 scripts/build.py benchmarks/performance/DeclarationPhases.lean
node benchmarks/performance/measure_declaration_phases.mjs
```

`LEANPRINT_BENCH_OUTPUT` chooses the Lean output directory; pass the same directory
as the browser script's positional argument when overriding it. Browser module
locations can be supplied through `PLAYWRIGHT_MODULE`, `ESBUILD_MODULE` and
`KATEX_MODULE`. Generated packets and reports default to the ignored
`output/host-performance/` directory. No additional runtime dependency was added.
