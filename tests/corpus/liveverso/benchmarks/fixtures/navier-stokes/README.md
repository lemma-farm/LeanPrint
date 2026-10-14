# Navier–Stokes optimization target

`NavierStokes.lean` is an unchanged, source-only snapshot of
`AnalysisDefsTargets/NavierStokes.lean`. `SOURCE.json` records its origin and
checksum; the upstream Apache license is in `LICENSE.txt`. No dependency tree
or build output is copied here. Keep this fixture fixed for comparisons.

Run from LiveVerso, supplying the AnalysisDefs project for its Lean dependencies:

```sh
npx tsx scripts/profile-document-index.ts \
  benchmarks/fixtures/navier-stokes/NavierStokes.lean artifacts/navier-index.json
LIVEVERSO_CONTINUE_ON_ERROR=true npx tsx scripts/profile-render.ts \
  /path/to/AnalysisDefs benchmarks/fixtures/navier-stokes/NavierStokes.lean \
  artifacts/navier-render.json
```

The first benchmark isolates source-position bookkeeping and verifies ownership
against the previous algorithm. The second measures native Lean checking and
printing, records formula hashes and errors, and checkpoints long runs. Timing
does not include VS Code webview painting. Unsupported declarations remain
explicit errors in the report; continuing does not turn them into successes.
