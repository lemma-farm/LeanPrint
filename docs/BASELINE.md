# Legacy rendering baseline

This corpus freezes the **working-tree bytes** currently present in AnalysisDefs and LiveVerso. It is a migration oracle, not a claim that either source worktree is clean or that every existing generated artifact was regenerated from the captured source. [The machine-readable manifest](../tests/corpus/manifest.json) records each source path, copied path, SHA256, size, assertion category, and expected behavior. `python3 scripts/capture_baseline.py --verify` checks every copied byte without touching the source repositories.

AnalysisDefs was captured from `/home/jaume/Projects/AnalysisDefs` at HEAD `3d715e08cf52600a60ca7ab2b97438ddafeb6205` **with modified and untracked files**. LiveVerso was captured from `/home/jaume/Projects/Research/ChatGPT/LiveVerso`; its Git repository has **no HEAD commit** and its files are staged, modified, or untracked. The exact status lists are in `sourceRepositories.*.git.workingTreeStatus` in the manifest. The capture is non-atomic: files were read in sequence while other work could continue. The copied byte hashes are the authoritative identity of this snapshot.

The source corpus contains all 35 Lean files under `tools/leanprint/tests`, all 8 Python test/validation files, the browser validator, all example and target drivers, all 21 LiveVerso test TypeScript files, its browser harness, and the fixed Navier–Stokes benchmark fixture. It also contains 80 source, configuration, license, and notice files from `AnalysisDefs`, `AnalysisDefsTargets`, and `AnalysisDefsTests`, including the large real Navier–Stokes source consumer. The original tests are copied byte for byte; none of their assertions or skips were edited. The explicit marker inventory finds 250 Lean renderer/diagnostic assertions, 78 named Python unit tests, and 65 named top-level TypeScript tests. Some Lean checks use custom elaborators or ordinary examples, so the marker count is a lower bound on exercised cases.

The fixed LiveVerso benchmark fixture and current AnalysisDefs Navier–Stokes consumer are different source revisions: their SHA256 values are `2be9b33e9d846ee8bf7e120c81da1abf89b205cf8652fece0590b5a3f6c40d6a` (1,335,706 bytes) and `fcec3e4b832751455f3275c8afe1d9f74fee16db181818fd8d57f47b1ccfb5ca` (1,692,996 bytes), respectively. Preserve both in testing; benchmark results for the frozen fixture do not certify the current consumer's larger document.

The isolated consumer project lives at [`tests/corpus/projects/analysisdefs`](../tests/corpus/projects/analysisdefs). Its source files, `library.json`, `catalog.json`, and toolchain are exact copies. Its adapted `lakefile.toml` requires pinned Mathlib and the new `leanprint-mathlib` profile at `../../../../packages/mathlib`; it removes the old `tools/leanprint` LeanPrint and LeanTeX source-library entries. The original Lake file and lock manifest are retained exactly under [`tests/corpus/provenance/analysisdefs`](../tests/corpus/provenance/analysisdefs). The replacement package and this consumer package must be built with one coordinated Lake dependency setup; no dependency tree or build output is copied into the corpus. The fixture intentionally leaves the original AnalysisDefs and LiveVerso trees untouched.

## Output parity gates

Eight current export JSON documents have ordered, inspectable declaration snapshots in [`tests/corpus/expected`](../tests/corpus/expected). Every entry records its name, kind, title, source type, root type/definition TeX, field names/bindings/TeX, and SHA256 of the complete visible presentation projection, including nested expression trees and logical layout. The comparison command checks all entries in order and identifies changed fields by declaration. These checks are stronger than declaration counts and independent of PDF binary metadata. The manifest also records exact SHA256 and structural metrics for 157 existing JSON, TeX, PDF, HTML, and LiveVerso release artifacts; 46 compact audit, validation, and reference JSON artifacts are copied as goldens. This includes the CKN and synthetic renderer exports needed to exercise the new Lean bridge. Large target documents and screenshots are hash-only.

| Export | Declarations | Fields | Source proof placeholders | Current parity check |
| --- | ---: | ---: | ---: | --- |
| CKN example, pretty | 17 | 22 | 3 | All visible entries, plus pinned upstream kernel comparison |
| CKN example, reference | 31 | 22 | Reference schema | Literal source entries, signatures, and HTML hash |
| CKN target | 9 | 10 | 0 | All visible entries and target type/body comparison |
| Heat target | 4 | 0 | 0 | All visible entries and target type/body comparison |
| KdV target | 9 | 10 | 0 | All visible entries; four API migrations are separately documented by the original validator |
| Coarse De Giorgi | 51 | 20 | 0 | All visible entries and logical-layout hashes |
| Coarse De Giorgi Mathlib | 55 | 20 | 0 | All visible entries and logical-layout hashes |
| Navier–Stokes | 873 | 937 | 213 | All visible entries and logical-layout hashes; its audit selects 504 declaration names |

For a candidate with the legacy export schema, run for example:

```sh
python3 scripts/capture_baseline.py --compare-json /path/to/new/navier-stokes.json --target navier-stokes
python3 scripts/capture_baseline.py --compare-json /path/to/new/coarse-de-giorgi.json --target coarse-de-giorgi
python3 scripts/capture_baseline.py --compare-json /path/to/new/kdv-targets.json --target kdv-targets
python3 scripts/capture_baseline.py --compare-json /path/to/new/ckn-expressions.json --target ckn-expressions
```

An updated schema needs a deterministic projection into these legacy visible-presentation fields before this gate can be used. An exact raw-output hash is an additional, stricter gate for reproducible builds. The current hashes were observed on disk, not independently regenerated during corpus capture.

## Existing execution contracts

The original AnalysisDefs entrypoint `python3 tools/leanprint/tests/check.py` builds CKN twice, runs every Lean fixture, Python unit tests, a pinned CKN comparator kernel check, and byte-for-byte JSON/TeX/PDF reproducibility. With `LEANPRINT_VERSO_PROJECT` it also rebuilds reference HTML twice. `python3 tools/leanprint/tests/check_targets.py` builds CKN, Heat, and KdV twice, checking 9/4/9 selected declarations, field coverage, no sorry placeholders, and exact artifact reproducibility. `tests/verify_targets.py` kernel-checks type/body preservation against frozen `tests/targets-baseline.json`, excluding four explicitly named KdV mathematical API migrations. `tests/verify_statements.py` compares the three CKN theorem types to an immutable fetched source with a pinned SHA256. The target drivers additionally export Navier–Stokes, Coarse De Giorgi, and Coarse De Giorgi Mathlib; these are covered by the target-level presentation snapshots even though `check_targets.py` does not build them.

The original LiveVerso commands are `npm test`, `npm run test:browser`, `npm run test:extension`, and `LIVEVERSO_MATHLIB_PROJECT=/path/to/AnalysisDefs npm run test:parity`. The parity command deliberately fails when its project variable is absent; ordinary integration tests can skip in that case. `npm run printer:check` verifies the packaged printer snapshot against its declared source. The TypeScript tests import LiveVerso's runtime modules, so the corpus copy is a source regression suite for the new adapter until those modules are migrated. The original Lean/Python scripts also assume their `tools/leanprint` path layout. The new runner compiles their copied Lean fixture files through this repository's isolated source map and executes separately ported Python claims against new schema-3 plans; running the archival scripts directly would test the old renderer or fail on paths.

No Lake or npm build was run during capture, to avoid concurrent updates to shared dependency trees. Byte integrity and the Navier–Stokes presentation snapshot self-comparison were verified at capture time. Later migration runs execute all 35 exact original Lean files and their named, SHA-pinned companions. The original atomic pass, its focused checks, and earlier diagnostics are preserved in [the corpus results review](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/reviews/CORPUS_RESULTS.md). The preserved TypeScript host tests have separate web/host migration status in the review documents.

The migration runner [`scripts/run_corpus.py`](../scripts/run_corpus.py) compiles each exact copied Lean fixture against this repository's modules and executes all 78 migrated Python claims through the new schema-3 bridge/plan and native TeX. Its original migration status and limits are archived in [`docs/reviews/CORPUS_RESULTS.md`](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/reviews/CORPUS_RESULTS.md). It must run after the compiler work has finished using the shared local build tree.

## Attribution

The corpus preserves both repositories' licenses and notices, AnalysisDefs' `LICENSES/` texts, the LeanTeX vendor license and upstream pin, LiveVerso's fixed Navier–Stokes fixture license, and AnalysisDefs' `library.json`/`catalog.json` provenance metadata. See [`tests/corpus/licenses`](../tests/corpus/licenses) and the manifest's `licenseFiles`. Copied mathematical statements retain the source's attribution and deliberate proof-placeholder status; the snapshot does not relicense upstream work.
