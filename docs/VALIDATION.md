# Validation status

**Final acceptance is pending.** The implementation has substantial executable and independently reviewed evidence, but the final source checkpoint still needs the complete target, corpus, visual, performance and reproducibility results. Do not read an earlier passing checkpoint as approval of later source edits.

The [acceptance contract](ACCEPTANCE.md) defines A01–A22. The generated [matrix](../output/acceptance/matrix.json) records individual commands, artifact hashes and limitations; it is an interim snapshot until the coordinator publishes final results. Historical failures and their repairs remain in the linked reports rather than being presented below as current defects.

## Evidence established at bounded checkpoints

| Area | Observed evidence | Limit |
| --- | --- | --- |
| Core and profiles | Current ordinary `lake build` passes 25 jobs and Core tests exit0 after literal-signature repair; typed scope/source/identity checks; environment-owned hooks and captured notation/printer dispatch. [Core](experiments/CORE.md), [profiles](experiments/PROFILES.md). | Final whole-target behavior is separate from these focused contracts. |
| Dictionary fidelity | Independent final-printer checks close the reported norm/inner-product/inherited-operation and named local/imported dictionary defects using shared compatibility guards and typed canonical witnesses. [Review](reviews/ARCHITECTURE_RECHECK.md#canonical-witness-follow-up). | This is evidence for specified regressions, not a proof of arbitrary custom notation fidelity. |
| Frozen corpus | A source-stable checkpoint passed all 35 originals or exact reviewed companions: 24 originals passed, 11 retained diagnostics were superseded only by 11 passing hash-pinned companions. All 53 behavior ports and 25 native layout ports passed. Aggregate: 49 pass, zero fail/block, 11 superseded. [Report](reviews/CORPUS_RESULTS.md). | Compiler fingerprint `8cdcea3e926ee1d5ea13ed9ef6130ba5f675d5f6c39f6b534fde5622dd3bd7d2`; subsequent source fixes require the final rerun. Originals remain immutable. |
| Native publication | Lean/Verso executable builds and runs without Python; all 25 native layout tests pass (77.587s), plus two separate physical section-pagination regressions (8.077s), including multi-page scopes. [Native TeX](experiments/LEAN_TEX.md). | Guarded optional binary build, no-Python smoke, Unicode extraction and byte-identical repeated sample PDF/TeX/trace pass. Full ten-output publication, reviewed semantic deltas and final screenshots remain separate gates. |
| Verso forms | Actual Manual and Slides output/browser probes pass. Blog components and public-API literate/reference fallbacks preserve mathematics, exact source and readable fallback. [Verso](experiments/VERSO.md). | A17 uses its allowed fallback route; full Blueprint package/site functionality is not claimed. |
| Navigation | Actual extracted repeated/shadowed binders and same-spelling constants retain distinct targets; independent browser checks exercise per-instance host links, callbacks, keyboard activation and no-JavaScript links. [Review](reviews/ARCHITECTURE_RECHECK.md), [runtime](experiments/RUNTIME.md). | Native term-level hyperlink coverage has limits described below. |
| Unsaved live host | Real Lean stdin plus a deliberate 1.2-second command: prose changes immediately, prior math is visibly stale at the first browser frame, then accepted current math appears; disk source stays unchanged. [Live](experiments/LIVE.md), [runtime](experiments/RUNTIME.md). | A concrete host fixture, not a full VS Code extension or incremental Lean server. |
| Kernel fidelity | Separate provisional CKN and target cases pass, with negative controls. [Fidelity](reviews/FIDELITY.md). | Final combined rebuilt-checkpoint result pending; four historical KdV API migrations retain explicit equivalence limits. |

The corpus contains 35 Lean files/250 assertion markers, 78 Python claims mapped one-to-one to 53 behavior plus 25 native layout methods, and 65 named TypeScript tests. The [web migration ledger](reviews/WEB_CORPUS.md) distinguishes portable replacements from original editor-host tests that were preserved but not executed.

## Remaining release evidence

The final coordinated run must establish all eight baseline outputs plus Coordinates and RenderGuide from current Lean source, final corpus results after the latest literal-signature/predicate-source changes, independent migration fidelity, complete native TeX/HTML consumed traces, inspected PDF/narrow/wide browser output, fixed NavierStokes timing and a reproducibility repeat. Current comparison ledgers document narrow reviewed differences; they are not blanket baseline waivers. See [CKN](reviews/CKN_DELTA_LEDGER.md) and [NavierStokes](reviews/NAVIER_DELTA_LEDGER.md).

Canonical schema 3/contract version 2 stores declarations once in ordered blocks; version 1 remains readable. Whole-wire hash differences are diagnostic only. Release fidelity checks visible mathematical/source content, formal inventories, logical evidence, exact source and independent renderer traces.

## Important capability limits

- **Native term navigation:** stock Verso formula output retains readable static mathematics and metadata. Rich per-term host actions use the opt-in renderer and instance-local bindings. Some parent-owned TeX command fragments across nested ownership boundaries remain callback-only rather than ordinary hyperlinks. The native TeX/PDF adapter has declaration anchors but **does not yet bind semantic terms to PDF destinations**. It has no term-level host resolver. No universal term-link guarantee is claimed.
- **Blueprint:** public Manual extension composition and documented source/math fallback pass. The inspected official Blueprint release requires Lean rc4 while this project pins rc2; its complete package, graph/cache and site pipeline are untested. Literate loaders discard opaque `.data` payload, so rich navigation metadata does not survive that fallback.
- **Performance:** small actual-plan browser measurements exist, including version 2. They separate fetch/parse, mount and visible stages; they do not establish cold Lean compilation or complete NavierStokes latency. The final large-plan report remains required.
- **Source isolation:** upstream Verso/Mathlib source trees were clean in the [audit](../output/acceptance/source-workspaces.json). AnalysisDefs/LiveVerso have concurrent changes that cannot be attributed from status alone. Optional Lake verification did refresh reused **VersoBlog build artifacts**; shared build trees were not untouched. The helper now rejects stale dependency rebuilds through a preflight.

## Final commands and evidence locations

Run shared builds only at the coordinator’s source checkpoint:

```sh
python3 scripts/capture_baseline.py --verify
python3 -u scripts/run_corpus.py --report output/acceptance/corpus-results-final.json
python3 scripts/targets.py --strict-layout
python3 tests/fidelity/run.py
python3 scripts/validate.py --full --report output/acceptance/full.json
```

The full validator also needs the completed matrix and actual inspected evidence in `output/acceptance/visual-review.json`; missing evidence remains blocked. Experiment reports contain the browser/runtime environment and exact specialized commands. Python is validation/migration infrastructure; production TeX uses Lean and Verso.

Source and artifact hashes are recorded in `tests/corpus/manifest.json`, each source-stable corpus report, target reports, browser/performance JSON and the acceptance matrix. Final reports must identify the source checkpoint they tested. This document will be shortened to the final observed outcome once those runs finish.

The current focused build evidence is pinned in `output/acceptance/root-lake-core.json`, `native25-section-final.log`, `native-pagination-final.log` and `verso-lake-final.log`. The two physical pagination tests are independent additions to the 25 legacy layout ports; they are not included in that count. Final full-output runs use the frozen native producer and must still be assessed separately.
