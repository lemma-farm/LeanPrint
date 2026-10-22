# Validation results

This is a historical checkpoint ledger. Each section describes its recorded
revision and scope, not the state of an arbitrary later checkout. For current
commands and suite selection, see [CONTRIBUTING.md](../CONTRIBUTING.md). The
Python wheel mentioned in older checkpoints has been retired; its renderer is
retained only as a test oracle.

## Cleanup follow-up (2026-10-19)

The cleanup removes 138 net implementation lines by reusing existing helpers,
sharing native validation runners and KaTeX asset loading, retaining the
declaration index already collected during validation, and accumulating TeX
fragments without repeated array concatenation. Public entry points, dependency
versions, supported contracts and mathematical presentation rules are unchanged.

The complete historical corpus passes 50 checks with zero failures or blocks:
20 original Lean fixtures pass unchanged and 15 have exact-diagnostic,
source-pinned passing companions. This includes 53 Python behavior checks and
30 physical native layout/pagination checks. Compiler fingerprints match before
and after execution (`output/cleanup-audit/corpus-full.json`). Browser evidence
records 169 passing Node tests, 70 Chromium mount checks, narrow/wide wrapping,
packed-package typing, and byte-identical CKN/CDG HTML, traces and embedded fonts
(`output/cleanup-browser/review.json`). All nine portable legacy web checks also
pass; their synthetic packets were repaired to satisfy the existing strict
contract, without weakening production validation or the original assertions.

Replaying ten saved plans gives byte-identical native TeX and traces against the
pre-cleanup renderer. Two examples had older saved preambles; an additional
comparison with the preserved `3085c77` executable establishes exact equality
for those examples too (`output/cleanup-audit/saved-plan-replay.json` and
`old-binary-replay.json`). Seven CLI error/help cases retain exact output and
exit status. Independent review found no remaining correctness issue.

All ten documents also regenerate from source through strict native PDF and
HTML. Navier's first process was terminated after export and planning; the
resumed renderer reproduced the exact fresh plan hash before producing both
outputs. The staged `targets-*.json` reports record this recovery explicitly.
All 135 generated-document checks and the exact Navier theorem-type kernel
certificate pass. Seven historical whole-wire comparisons remain diagnostic
schema-change exclusions, not missing required checks.

All 51 compiler/profile/review fixtures pass. Two obsolete review assertions
were repaired to check the responsible planning stage and the exact positive
real domain while retaining ordered conditions and binder references. Nine
additional native alignment, article, logical-flow and embedding checks pass.
The optional native executables rebuild successfully; the new binary passes
106 native/browser contract cases. Manual, Blog, literate, interactive, Slides,
ProofWidgets and actual unsaved-buffer Lean compilation checks pass. Both CLI
security gates pass after repairing their malformed synthetic input; the HTML
escaping assertion is unchanged. The consolidated evidence and resolved harness
failures are recorded in `output/cleanup-audit/final-validation.json`.

The checked working tree also contains separate planner and browser wrapping
work in `LeanPrint/Core/Plan.lean`, `tests/Core.lean`, `web/reading-flow.ts`,
`web/mount.ts`, and `tests/browser/wrapping.mjs`. These edits are preserved
and excluded from the cleanup commit; the reports distinguish browser checks
before and after the concurrent wrapping changes. The combined checkout again
passes all 169 Node tests, 70 Chromium mount checks, and wrapping at
700/360/320 px, with all 46 browser input hashes stable during execution
(`output/cleanup-browser/combined-checkout/review.json`). Evidence is local under
`output/cleanup-audit/` and `output/cleanup-browser/`. This does not certify a
fresh dependency download or the complete LiveVerso editor application.

## Rendering checkpoint (2026-10-19, `3085c77`)

Evidence paths below refer to local, regenerable artifacts in the gitignored
`output/` directory.

All eight frozen source consumers regenerated fresh legacy exports, canonical
plans, strict native PDFs and HTML, and passed. The target runner's 366 Lean,
Python, TypeScript and configuration inputs had identical start/end SHA-256
`c931fa6a3975cc9566239be8f0f70d9cac3c4d3769b14488684786c5eae2b352`.
All 1,049 selected declarations were accounted for: 935 rendered and 114
explicit Navier fallbacks, with none omitted or unavailable. The
target report (`output/acceptance/targets-regression-final.json`) and its
adjacent source fingerprints record commands, fresh products and hashes.

The eight frozen PDFs contain 341 pages: 279 Navier–Stokes pages and 62 across
the other seven targets. Reviewers inspected contact sheets for every page and
enlarged six former Navier trouble spots and 29 smaller-target pages; word-box
checks found no text outside a page. Fourteen Navier punctuation words extend
0.8–2.6 pt beyond the nominal body edge but remain visible inside the page.
The Navier review (`output/layout-audit/final/navier/review.json`) and
seven-target review (`output/layout-audit/final/frozen-small/review.json`)
bind those findings to the final PDF hashes. This is visual/layout review,
not a mathematical proof or pixel equality claim.

The final generated-artifact gate (`output/acceptance/targets-regression-generated-final.json`)
passes all 135 required checks, including visible text, source/provenance,
nested scopes, renderer traces and the renewed kernel certificate for the
exact archived/current Navier theorem type. Seven old whole-wire comparisons
remain blocked as schema-change diagnostics only; one passes. The 35 acceptance
unit tests pass. A final Lean-only replay of all 35 frozen fixtures gives 20
direct passes and 15 exact-diagnostic reviewed supersessions; all 15 matching
companions pass. Its 38-pass, 15-superseded, zero-fail report has one explicit
partial-scope marker because Python/native suites were deliberately excluded.
Those suites have separate evidence: the earlier full corpus report passed its
Python ports, and the current native physical suite passed all 30 tests. The
Lean-only report (`output/acceptance/regression-corpus-final-lean.json`),
kernel certificate (`output/acceptance/fidelity-navier-type.json`) and
native test log (`output/acceptance/native-code-layout-tests.log`) identify
their distinct inputs and scope.

The ordinary CLI also produced current AnalysisDefs CKN and Coarse De Giorgi
drafts from their separate project checkout: seven and 21 pages. All 28 pages
were visually reviewed; browser checks reported zero KaTeX errors and 148
navigation callbacks retained their declaration context. Their
CKN (`output/layout-audit/final/ckn/review.json`) and
Coarse De Giorgi (`output/layout-audit/final/cdg/review.json`) reports are
separate from the 341-page frozen-consumer corpus.

## Earlier frozen-consumer checkpoint (`d7a27e6`, 2026-10-19)

At source revision `d7a27e6`, the frozen corpus run passed 50 checks with zero
failures or blocks; 15 original fixture expectations have separately passing,
reviewed companions. Its compiler-source fingerprint was identical before and
after the run. Seven of eight targets regenerated from frozen source through
strict native PDF and HTML. Navier–Stokes freshly exported its legacy document
and plan and rendered HTML; its strict PDF remains blocked by a native TeX
overflow, so this checkpoint does **not** establish eight-PDF acceptance.

The generated-output review of these preserved artifacts reports 133 required
checks passed, zero failed and two blocked: the missing Navier–Stokes PDF and
the composite migration gate that requires it. All visible-text, source,
kernel-type and nested-scope checks now pass against exact source- and
type-pinned review pairs. Seven historical whole-wire comparisons remain
blocked as diagnostic-only schema-change checks; they are not release gates.
The reports are `output/acceptance/regression-corpus-final.json`,
`output/acceptance/targets-regression-interrupted-d7.json` and
`output/acceptance/targets-regression-generated-d7-reviewed.json`. Later
sections describe earlier, differently scoped checkpoints. The current
checkpoint above covers the subsequent native and profile changes.

## Direct source-file PDF command (2026-10-18)

The native command is `leanprint FILE.lean`, with optional `-o FILE.pdf`.
The real file check covered project discovery from outside the project, paths
with spaces, an ordinary file without LeanPrint imports, default output without
sidecar files, and preservation of the previous PDF after a Lean error.
Both native executable names build and show the same command help.

Whole-file compiler checks cover local notation, later global annotations,
unannotated declarations, literal fallback, field descriptions, scoped-section
coercion attachment, and authored groups/notes. Registered presentation callbacks
are excluded only from implicit selection; explicit selections remain available.

Full CKN and Coarse De Giorgi PDFs were built from unchanged copies of the
current AnalysisDefs sources against this checkout, reusing installed dependencies.
The source-only validation project was removed afterwards. With user approval,
AnalysisDefs was then pinned to `1215da1` and both commands were run directly in
the original checkout, producing PDFs beside their source files. Their extracted
text matches the inspected drafts. The generated PDFs are 4 and 21 pages; these
are draft checks, not a rerun of the full historical corpus or browser suite.

## CKN body presentation review

The three updated `ckn-expressions` body approvals retain the immutable golden
and frozen source. The exact new TeX SHA-256 values are:

| Definition | Approved body SHA-256 | Source-backed change |
| --- | --- | --- |
| `testFunctions` | `884f5a782e4d22270e92119bb34cd0af2569dae9e34bdb5f0b2b3fbe0e9add3f` | Centered aligned comprehension; the smoothness exponent retains the explicitly authored `(⊤ : ℕ∞)`. |
| `aeHolderNormOn` | `abe41b7a1fcdd882f466d58b784a90a2f6831a642f3dd13b45a42851eca43c80` | Aligned infimum, representative and a.e. condition; norm bars correctly describe the seminormed vector-valued codomain. |
| `singularSet` | `50981923899d9fd636336feb6dd9d26fe1189be6576e9a088bdf2d93a04af07c` | Centered aligned comprehension retains cylinder membership and negated Hölder regularity. |

Review compared [the frozen source](../tests/corpus/analysisdefs/examples/CKN.lean)
at lines 62–67, 249–255 and 269–271 with the golden and current exported bodies.
Their explicit application/binder trees agree under binder renaming, and the
declarations' Lean type strings are unchanged. The selected plans retain every
condition and the corresponding binder references, including the repeated
representative and evaluation variables in the Hölder norm. This is a source,
plan and TeX review, not a new kernel-equivalence proof or raster review.
The [acceptance checker](../tests/test_acceptance.py) pins exact old/new pairs;
these approvals do not normalize away other changes.
For `testFunctions` and `singularSet`, restoring only `[t]` after the outer
`aligned` in the final TeX reproduces each prior approved body hash exactly;
the centered layout changes no operand, binder or referenced condition.

## PDF presentation restoration

The [comparison and architecture review](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/reviews/PDF_PRESENTATION.md) separates
shared editorial selection from native physical layout and the example article
host. Coarse De Giorgi Mathlib returns from 32 to 21 pages (the frozen old PDF
has 21); KdV returns from four to three (the old PDF has three).
The [portable evidence](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/reviews/PDF_PRESENTATION_EVIDENCE.json) records exact
inputs, renderer and output hashes, visual-review scope and validation results.

- Ten preserved inputs replan successfully: 1,054 declarations and 26 supplied
  presentations; 48 frozen publication plan/provenance checks pass. Source
  packets and theorem-owner checkouts are unchanged by this work.
- All ten PDFs pass strict layout checks; all 330 pages were reviewed in
  contact sheets with representative enlargements. Native and browser traces
  agree exactly across 16,278 events.
- Core and compiler fixtures, the actual long-set extraction regression,
  43 shared contract cases, 81 Node tests and 29 Chromium checks pass.
- All 30 native layout/pagination/specification tests pass, including measured
  fit, mathematical trace preservation, physical column positions, nested
  enumeration captions, exactly-once introduction labels and continuation
  headings. The aggregate validator includes the new specification gate.
- Native independent-fragment embedding and Manual, Blog, literate,
  reference-fallback, interactive and pinned Slides probes pass. Python oracle
  smoke and 37 quick architecture/corpus checks pass.

Contract version 3 makes selected introductions and field descriptions explicit;
strict v1/v2 readers preserve historical selections. Update consumers before
emitting v3. This is a focused presentation checkpoint: the original full
acceptance matrix and kernel fidelity proofs below were not rerun, and this
work does not establish incremental editing latency.

## LiveVerso review corrections

The review of `de3bbd8` exposed selection-dependent vocabulary and colliding
TeX fragment anchors. Both are corrected; see the updated
[host contract](HOST_INTEGRATION.md) and [review record](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/reviews/HOST_INTEGRATION.md).

- Presentation-context regressions cover singleton, batch, reordered and
  repeated selections; default/explicit vocabulary; fallback evidence; captured
  scoped notation, options, late annotations and printers; legacy batch scopes.
- Two independently compiled copies of a theorem compose into a real PDF with
  four distinct start/end labels and hyperref destinations, declaration numbers
  01/02 and section numbers 4/5. Duplicate resolved anchors within a render are
  rejected, including lower-level plans with unknown selection inventory.
- Default TeX and traversal traces remain byte-identical for Unicode, full
  Navier–Stokes and CKN plans. The full 469-page PDF suite was not rerun.
- 52 Node tests, 27 shared native/browser contract cases, 29 real Chromium
  checks, the packed strict TypeScript/JavaScript consumer, and the actual
  unsaved-buffer integration test pass. Browser initial mounts, changed updates
  and no-op updates validate once per call, with no mutable-identity cache.
- Root compiler/CLI and optional native builds pass. Quick checks pass:
  5 architecture and 32 corpus checks. Independent Astra/Sol cross-review found
  the lower-level anchor case above; its added regression and physical PDF
  rerun pass.

Three actual large declarations were measured through extraction, planning,
serialization and browser stages. Packets remain 3.16–4.35 MB; extraction
dominates the measured pipeline. See [raw samples and methodology](reviews/DECLARATION_PERFORMANCE.md).
This is not a LiveVerso worker or transport benchmark. No runtime dependencies
or upstream Verso/LiveVerso source changes were added.

## Independent host integration follow-up

The follow-up adds a declaration compiler, strict browser contract boundary,
per-occurrence mounts, importable browser package, and a reusable TeX body apart
from the article example. See [the handoff](HOST_INTEGRATION.md) and
[review/verification record](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/reviews/HOST_INTEGRATION.md). This closes the
previously missed malformed-plan parameter-loss and field-styling cases.

Verified on the pinned toolchain:

- Root Lean build and declaration API fixture, including captured notation,
  options, source ownership, repeated selections and native decoding; existing
  CompactLambda and NotationApplicability fixtures also pass.
- Old-vs-new batch HeldOut pretty/reference exports are byte-identical after
  compiling the old two source modules into an isolated, cleaned overlay.
- All ten existing publication plans pass the new browser decoder. Fresh native
  TeX for all ten is byte-identical to the recorded artifacts, with identical
  traversal traces. The full 469-page PDF corpus was not regenerated in this pass.
- 51 Node contract/render/runtime tests, 27 shared native/browser acceptance and
  rejection cases, 26 real Chromium mounting/style/iframe checks, and the actual
  unsaved-buffer integration test pass.
- The built browser package passes an isolated packed-package test: ordinary
  strict TypeScript NodeNext compilation, public JavaScript imports, and pure
  rendering without DOM globals.
- Quick architecture/corpus checks pass (5 architecture and 32 corpus checks),
  as do Python renderer smoke and isolated installed-wheel TeX/HTML/PDF smoke.
- The documented Lean PDF example compiles, renders with strict LuaLaTeX checks,
  and agrees with the CLI's TeX. Its single page was inspected. KdV wide/narrow
  browser views were inspected and its mathematical traversal trace is unchanged.

No LiveVerso application was modified or benchmarked. Full-document transport
still retains audit evidence, and direct typed extraction is still a future
replacement for the internal historical bridge. These are separate from the
implemented host API. No new runtime dependency was added; TypeScript is an
explicit build-only dependency for portable package declarations.

## Original publication baseline

**All 22 acceptance gates passed at the original checkpoint.** The aggregate validator reported **161 required checks passed, zero failed and zero blocked** for implementation [`1c03cb5`](https://github.com/jaumededios/LeanPrint/commit/1c03cb5), the pinned Lean/Verso dependencies and captured corpus. Later evidence/documentation changes were recorded by file hashes. These historical results establish the tested scope below; they are not a fresh aggregate run of the host integration follow-up.

The archived [portable evidence record](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/reviews/FINAL_VALIDATION.json) contains commands, per-gate results, source/artifact hashes, raw performance samples and review limits. Detailed `output/acceptance/` reports and generated PDFs/HTML are gitignored; their paths identify locally regenerable artifacts, not downloadable repository files.

## Verified scope

- **Ten complete documents, twice:** all eight baseline targets plus Coordinates and RenderGuide regenerate through native strict TeX/PDF and HTML. All 70 controlled JSON, plan, TeX, PDF, HTML and trace artifacts match byte-for-byte across both runs. Source-module fingerprints, migration provenance, coverage and diagnostics also agree. Compiled imports and OS caches may be reused.
- **Migration and mathematics:** 130 generated-artifact checks pass, including all 180 Navier nested theorem chains. Navier retains 873 declaration occurrences and 937 fields: 757 rendered, 116 explicit fallbacks, zero omitted/unavailable. Kernel checks establish three pinned CKN theorem-type equalities, 40 target type and 18 body equalities, plus the exact historical/current Navier type pair. Only named source-reviewed presentation differences are accepted. Four historical KdV API changes remain explicitly excluded; existing source proof placeholders are not certified proofs.
- **Corpus:** all 35 frozen Lean files execute: 23 pass unchanged; 12 exact reviewed diagnostic changes have passing SHA-pinned companions. All 53 Python behavior ports, 25 native layout ports and two additional pagination tests pass. The atomic report is 50 pass/zero fail/block/12 superseded, with identical source fingerprint `41c8f87341442eef7f2ce24a9bb8a597c4a211be3e5689d0c84ced653f6363c4`. The expanded 17-Lean/three-verifier suite also passes. Historical TypeScript claims are mapped to current-host tests or explicit exclusions; the original VS Code suite is preserved, not claimed executed. [Corpus](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/reviews/CORPUS_RESULTS.md), [web migration](reviews/WEB_CORPUS.md).
- **Actual output:** 469 PDF pages reviewed, 20 browser views inspected at 360px/1200px, zero overfull/missing-glyph or browser/KaTeX errors, and 16,247 equal TeX/HTML trace events. Nine PDFs reused inspection only after exact hash equality; changed Navier output was rerastered across 376 pages and reviewed through 32 contact sheets plus 14 enlarged pages. Long browser formulas scroll within rows. Contact sheets do not establish every small glyph at full resolution.
- **Composition and review:** native Manual/Slides and documented Blog/literate/reference fallback probes pass. Host-specific navigation, actual unsaved Lean compilation and stale-result handling pass. Root Lean-only build, optional native CLI/direct-binary checks, isolated reference-wheel installation and independent Astra/Sol finding dispositions pass. [Verso](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/experiments/VERSO.md), [review dispositions](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/reviews/SOL_REVIEW.md).

Seven old whole-wire hash diagnostics remain separately marked blocked because the transport schema changed; the independent visible/source/logical migration gates pass. They are not missing release checks.

## Measured performance

Each browser case has three fresh-context observations and five reused-plan mounts:

| Input | Fresh browser time to visible, median | Reused-plan visible time, median |
| --- | ---: | ---: |
| Small, 14 declarations | 219.09 ms | 31.4 ms |
| Navier, 873 declarations | 11.25 s | 7.87 s |

The full Navier plan is **293.5 MB**. One actual wrapper export → Lean plan → browser-visible run took **126.16 s**. This imports an already compiled 1.69 MB owner through a 333-byte wrapper; it does not re-elaborate the owner or rebuild dependencies. Fresh browser contexts reuse a browser process and potentially warm OS caches; repeated browser timings exclude Lean compilation. These are measured baselines, not latency guarantees.

The live host fixture displayed new host prose and explicitly stale prior math at the first frame (14.5 ms); new math appeared after 2.38 s including a deliberate 1.2 s Lean delay, without saving the source. [Runtime methods and limits](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/experiments/RUNTIME.md).

## Capability limits

- Native PDF has declaration anchors but **does not bind semantic terms to PDF destinations**; it has no term-level host resolver. Browser/opt-in Manual navigation uses per-instance host bindings; some complex parent-owned TeX segments remain callback-only.
- A17 uses its allowed public-API fallback path. Full official Blueprint requires rc4 versus this project’s rc2 pin and is untested. Literate loaders drop opaque custom payload, so rich navigation metadata does not survive that fallback.
- The concrete live adapter starts fresh whole-document Lean processes. It is not an incremental editor server or complete VS Code integration; host prose and editor URI/range mapping belong to the host.
- Optional packages reused pinned existing dependencies; a fresh network install is untested. Upstream Verso/Mathlib source trees are clean. Owner workspaces changed concurrently and their status cannot attribute edits; an earlier optional Lake verification refreshed shared VersoBlog **build artifacts**, without upstream source edits.
- Arbitrary custom notation remains trusted presentation code. Passing this corpus is not a universal Lean/Mathlib fidelity proof.

## Reproduce

Follow [INSTALL.md](INSTALL.md) for the pinned toolchain and optional validation runtimes. Core and native rendering do not require Python; these commands orchestrate validation:

```sh
python3 scripts/capture_baseline.py --verify
python3 -u scripts/run_corpus.py --report output/acceptance/corpus-results-final.json
python3 scripts/targets.py --strict-layout --examples --report output/acceptance/targets-final-first.json
python3 scripts/targets.py --strict-layout --examples --report output/acceptance/targets-repeat.json
python3 scripts/compare_runs.py output/acceptance/targets-final-first.json output/acceptance/targets-repeat.json --report output/acceptance/reproducibility.json
python3 tests/fidelity/run.py
python3 scripts/validate.py --full --report output/acceptance/full.json
```

The full validator requires the actual inspected visual evidence and complete matrix; it does not manufacture those approvals. Earlier overflow, proof-witness, checker and non-atomic test-loader failures remain archived, with repairs and superseding exact evidence recorded in the portable manifest.
