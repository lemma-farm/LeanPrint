# Validation status

**The requested release is not complete.** This is an evolving evidence report, not a pass certificate. The machine-readable [acceptance matrix](../output/acceptance/matrix.json) records exact commands, artifacts, hashes, observed results and limitations for A01–A22. That generated file may not be present in a fresh checkout; the durable reports linked below retain the evidence narrative. The [acceptance contract](ACCEPTANCE.md) remains authoritative.

This report was assembled after implementation checkpoint `f8fa5005ff13d2756a87512b6150e92075e4d8d6` while repairs and target builds continued. Evidence identifies bounded source/artifact checkpoints; a later source fix does not retroactively pass an earlier failed run. No shared build was launched to assemble this report.

## Current gate summary

| Gate | Status | Scope |
| --- | --- | --- |
| A01 | PASS | Lean-only core |
| A02 | PASS | Upstream/source isolation |
| A03 | PARTIAL | Schema validation |
| A04 | PARTIAL | Identity/source provenance |
| A05 | PASS | Scope and captured profiles |
| A06 | PARTIAL | Source-explicit types |
| A07 | PARTIAL | Semantic compaction |
| A08 | PARTIAL | Visible fallback |
| A09 | PARTIAL | Authoring/imported selection |
| A10 | PARTIAL | Legacy corpus execution |
| A11 | FAIL | Fresh full-output parity |
| A12 | PARTIAL | Independent kernel fidelity |
| A13 | PARTIAL | Shared consumed plans |
| A14 | FAIL | Native PDF publication |
| A15 | PARTIAL | Browser/navigation/visual quality |
| A16 | PASS | Manual/Slides/generic adapters |
| A17 | PARTIAL | Other host/literate support |
| A18 | PARTIAL | Live unsaved/versioned integration |
| A19 | BLOCKED | End-to-visible performance |
| A20 | PARTIAL | Full reproducibility |
| A21 | PASS | Held-out generic reuse |
| A22 | PARTIAL | Docs/dependencies/review closure |

Five focused gates pass; fourteen remain partial, two have failed full-output evidence, and the large-corpus performance gate is blocked. Partial means useful evidence exists without satisfying the full requirement. The matrix must be refreshed after final coordinated results, not used to hide remaining work.

## Strongest observed evidence

- [Core architecture](experiments/CORE.md), [scoped profiles](experiments/PROFILES.md) and the [independent recheck](reviews/ARCHITECTURE_RECHECK.md) establish Lean-only dependency direction, actual scope/import isolation, captured printer dispatch, structured reference ownership and source distinctions. The current printer integration artifact contains 58 assertions; the independent review reran 49 assertions at its earlier checkpoint. Those are different evidence snapshots.
- [Native Verso tests](experiments/VERSO.md) exercised Manual HTML/TeX/CSS, Slides HTML/browser math, generic nodes, Blog components, a synthetic literate docstring and source-reference coexistence. The native optional package and binary built; the binary runs without Python. Full Blog/Blueprint/editor integration is not implied.
- [Native TeX](experiments/LEAN_TEX.md) uses Verso’s TeX representation. The owner’s private run passed 25 layout tests, including a long formula and a five-page theorem, in 58.049 seconds. Its temporary outputs/log were cleaned; the authoritative coordinated rerun remains necessary. The earlier native sample predates the latest font repair.
- The first full target run passed only CKN reference: 31/31 frozen visible entries, 558 exact source spans, and 57 matching TeX/HTML trace events. Other mathematical targets failed conversion/compilation; Coordinates and RenderGuide failed PDF publication at that checkpoint. Owners have repairs and scoped-profile migration work underway. NavierStokes’s matching 873 declarations/937 fields does not establish formula parity.
- [Kernel fidelity](reviews/FIDELITY.md) provisionally passed the target case: 19 selected declarations, 40 type equalities, 18 body equalities and a rejected false-declaration control. The pinned CKN case is pending; four historical KdV API changes and their dependent users/helpers limit equivalence claims.
- [Live integration](experiments/LIVE.md) and [runtime/browser evidence](experiments/RUNTIME.md) cover real unsaved Lean stdin, a bounded client queue, stale-result rejection and an accepted plan mounted in Chromium. This uses fresh whole-document compiler subprocesses, not an incremental editor server. Full editor UI and slow-command prose responsiveness remain unproven.

## Corpus and current blockers

The frozen corpus contains 35 Lean files with 250 explicit assertion markers, 78 named Python tests, and 65 named TypeScript tests. [The corpus report](reviews/CORPUS_RESULTS.md) distinguishes preserved tests, actual ports and pending execution. Fifty-three Python ports exist; seven independent ports passed, while 46 need current fresh plans. Twenty-five native layout equivalents need the authoritative run despite the owner’s successful private check. [The web ledger](reviews/WEB_CORPUS.md) maps all 65 originals; nine portable web/Chromium tests pass, but the original editor extension suite was not run.

The old partial Lean run was invalidated by concurrent source edits. It is diagnostic evidence, not an all-35 verdict. Seven explicit-type differences in five fixtures have a narrow [FB-06 ledger](../tests/corpus/adaptations/fb06.json); this does not waive unrelated failures or rewrite the frozen originals.

The latest independent review still has a P1 instance-fidelity finding: distinct noncanonical inner-product dictionaries can collapse to the same notation. Source repairs require independent final-dispatch and output verification before that finding closes. Full-target parity, all-page/narrow-wide visual review, final reproducibility and fixed NavierStokes performance also remain open.

## Performance boundary

The 14-declaration actual printer plan has three fresh-browser-context and five reused-context measurements. Median mount/visible latency is 43.1/91.4 ms and 17.7/45.3 ms respectively. Fresh contexts reuse the browser process and OS caches. These are browser projection measurements, not cold Lean compilation or complete editor-to-visible latency. The required NavierStokes plan/measurement is absent in the default report, so A19 remains blocked.

## Source-workspace audit

[The coordinator’s audit](../output/acceptance/source-workspaces.json) records baseline/current AnalysisDefs and LiveVerso status and clean pinned upstream Verso/Mathlib source trees. AnalysisDefs/LiveVerso are concurrently edited, so status changes cannot simply be attributed to this task. No upstream source edits or copied genre dispatchers were found.

A normal optional Lake package check unexpectedly refreshed several reused **VersoBlog build artifacts**. Thus source isolation is supported, but a claim that shared build trees were untouched would be false. The helper now uses a no-build preflight to reject stale dependency targets. No second dependency tree remains.

## Reproduce and finish

Run shared builds only at the coordinating checkpoint:

```sh
python3 scripts/capture_baseline.py --verify
python3 -u scripts/run_corpus.py --report output/acceptance/corpus-results-authoritative.json
python3 scripts/targets.py --strict-layout
python3 tests/fidelity/run.py
python3 scripts/validate.py --full --report output/acceptance/full.json
```

The full validator also requires a complete matrix and actual inspected PDF/narrow/wide HTML evidence in `output/acceptance/visual-review.json`. Missing artifacts remain blocked. Historical Python renderers/wheel tests are optional migration oracles; they do not replace native Lean/Verso production acceptance. Exact browser environment and adapter commands are in the linked experiment reports.

## Recorded artifact identities

These hashes anchor the evidence snapshot and may change when a named artifact is regenerated. They are not substitutes for passing assertions.

| Artifact | SHA-256 |
| --- | --- |
| `tests/corpus/manifest.json` | `959a8a3acdf75a46709df6ad8d114aa41838eb6ff6fafd3e237faf8050626cc6` |
| `output/acceptance/targets.json` | `0907a9a9d1012e298a98a7356504dcca7ba05a8a1cbbec53d0590763d346414f` |
| `output/acceptance/printer-integration-results.json` | `b00456fcc472d76d35d69a51702c6b2c49afc68e721efe279dc8fdfdfa9887a6` |
| `output/acceptance/live-plan.json` | `3e85b753e39bcc825c2dea12a81d07de15d05e4faf12fddd94d688e0aa79d276` |
| `output/acceptance/live-snapshot.json` | `3c2f94c083aa73e5d5a380f97441880920cfeaf2a7f016a3538fde49a355763b` |
| `output/acceptance/browser/performance-printer.json` | `95b526ecdd880d8b047153349ffc5244cdfc576d9becb6988b684b041d3f2f30` |
| `output/acceptance/fidelity-targets-provisional.json` | `346ca70300b82f12f8b1650aadb2baf6dfc112fb9a85e196b1806c0d13888c46` |
