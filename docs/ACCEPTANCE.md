# Acceptance contract

This is the release checklist for the requested implementation, not a list of completed features. `PASS` requires a named command/artifact and observed result. `FAIL`, `UNTESTED`, `SKIPPED` and `BLOCKED` do not satisfy a required gate. `PARTIAL` means some subcases have evidence and others remain open. The implementation/validation report must record exact commands, versions and artifacts for every gate.

## Required matrix

| ID | Requirement and measurable oracle | Required evidence |
| --- | --- | --- |
| A01 | Lean-only core has zero Mathlib, AnalysisDefs, Verso or host dependencies | Clean core build, import audit and dependency graph |
| A02 | No edits/shadow/copies of upstream Verso dispatchers; source workspaces remain untouched by this task | Before/after source state, adapter import review, dependency provenance |
| A03 | Stable versioned typed document/plan; malformed or unsupported input fails explicitly | Lean/Python/TS contract tests, round-trip and version rejection |
| A04 | Identity, scope and provenance survive serialization | Shadowed binders, two record receivers, source byte spans, missing imported source, reference-integrity tests |
| A05 | Registration scope/priority/order and declaration-time capture | Distinct local scopes, later registration, imported rules, ties and operand-order negative tests |
| A06 | Source-explicit types distinguished from inferred types | Paired explicit/inferred numerals/coercions through compiler, plan and both emitters; expected differences authored independently |
| A07 | Mathematical compaction preserves dependencies | Quantifier alternation, proof-dependent restrictions, inequality shared operands, conjunction provenance, lets, nested destructuring, inherited fields |
| A08 | Unknown mathematics remains visible | Literal/generated-source distinction, diagnostic/fallback test, strict-publication failure test, no silent omissions |
| A09 | Existing authoring commands and imported `#render` | Compile compatibility examples and standalone imported-selection fixture without modifying the source owner |
| A10 | Legacy corpus imported and executed | Manifest and hashes, all 35 original Lean fixture files / 250 explicit markers accounted for, eight Python test/driver files / 78 named unit tests assessed, 21 LiveVerso TypeScript test/support files / 65 named top-level tests accounted for; adaptation/exclusion recorded per test |
| A11 | Fresh current-output regeneration | All eight manifest outputs below plus Coordinates/RenderGuide regenerated from Lean with declared source/dependency revision; entry/field/selection inventories and notation coverage |
| A12 | Independent mathematical fidelity checks | Pinned CKN comparator digest/kernel equality and target-baseline checks; four historical KdV API migrations explicitly excluded from notation-only equality and separately documented |
| A13 | One consumed plan for PDF/live | Equality of canonical plans captured at both emitter entry points for whole documents; grouped fields, bounded binders, macro assets and scope examples included |
| A14 | TeX/PDF publication succeeds | PDF compile for all full mathematical targets, audit and page count, no unexplained overflow/clipping, representative actual page images reviewed; deterministic repeat where supported |
| A15 | Browser output is usable | Browser automation at narrow/wide widths, no JS errors, no unexplained horizontal overflow, source fidelity, links/hover targets and whole-document navigation; screenshots reviewed |
| A16 | Actual Verso Manual, Slides and basic/generic integration | Compile/render each adapter with clean pinned upstream; assert visible content and assets, not just construction of an AST |
| A17 | Blueprint/blog/docstring/literate behavior is explicit and verified | Actual host smoke examples or documented public-API fallback tests preserving source/math; tested fallback capabilities and untested rich/full-package capabilities are distinguished; no universal support claim |
| A18 | Unsaved/versioned live semantics | Simulated and integrated out-of-order completion, cancellation race, import/profile invalidation, unsaved input, stale label and bounded work |
| A19 | Complete, honest performance measurements | Fixed corpus/source hashes, cold and warm runs, stage times plus end-to-visible, environment and failures; compare only equivalent work |
| A20 | Reproducibility and coverage accounting | Two fresh runs compare canonical plans/JSON/TeX and normalized or controlled PDF/HTML; selected/rendered/fallback/omitted counts match inventories |
| A21 | Held-out reuse | At least one independently authored non-PDE fixture exercises generic rules without new backend or target-name switches |
| A22 | Documentation, credit, minimal dependency budget and independent review | Lean-native CLI using optional Verso-native TeX AST/public callbacks, with no Python production requirement or duplicate TeX framework; justified optional host/math dependencies; installation/API/schema/migration/limitations docs, licenses and origins for copied code, independent Astra/Sol review with disposition of findings |

The byte-integrity and legacy replay evidence is recorded in [BASELINE.md](BASELINE.md); `python3 scripts/capture_baseline.py --verify` checks copied corpus hashes, and `python3 scripts/capture_baseline.py --compare-json candidate.json --target navier-stokes` checks an ordered visible-presentation baseline. Those are partial evidence for A10/A11, not fresh extraction or all-target completion.

Initial matrix status is UNTESTED until linked evidence is published. A report may supersede individual statuses but not silently remove a gate. Numerical performance targets may be added after recording baseline results; throughput claims require identical measured scope.

## Current-output baseline

The corpus inventory observed the following current artifacts. These are baseline observations to verify against the captured source revision, not eternal constants. Counts changing because source workspaces evolve require a reviewed manifest update. Missing source entries cannot be explained away by matching only a total. Old generated artifacts can lag concurrently edited source; report replay parity and fresh-source regeneration separately. Differences mandated by newer explicit feedback (for example, source-explicit real type markers) require named reviewed exceptions with independent regression expectations; this is not a general waiver of parity.

| Output | Declarations / source entries | Structure fields | Additional checks |
| --- | ---: | ---: | --- |
| CKN example, pretty | 17 | 22 | Three existing source proof placeholders retained and reported |
| CKN example, reference | 31 | 22 | Literal notation definitions, source download, generated signatures and separate mathematical previews |
| CKN target | 9 | 10 | Selection and imported ownership |
| Heat target | 4 | 0 | Measures, limits and derivative base points |
| KdV target | 9 | 10 | Intrinsic norm/profile conventions; historical API migrations separated |
| CoarseDeGiorgi target | 51 | 20 | Quantifiers, finite geometry and conditions |
| CoarseDeGiorgiMathlib target | 55 | 20 | Mathlib-level alternative representation |
| NavierStokes target | 873 | 937 | Existing audit lists 504 selections; reconcile selection vs expanded declaration inventory explicitly |
| Coordinates example | Manifest determines exact count | Manifest determines exact count | Nested coordinate/destructuring fidelity |
| RenderGuide example | Manifest determines exact count | Manifest determines exact count | Imported `Function.Injective`, `Nat.add_comm`, order and titles |

The exact required output keys are `ckn-expressions`, `ckn-reference`, `ckn-targets`, `heat-targets`, `kdv-targets`, `coarse-de-giorgi`, `coarse-de-giorgi-mathlib`, and `navier-stokes`. Coordinates and RenderGuide are additional authoring examples.

For each target retain: source hash, source/dependency/toolchain revision, selected identities, expanded declaration/field identities, mathematical plan hash, diagnostics/fallback count, emitted artifact hashes and build outcome. Capture page screenshots for every page for inspection; record which pages/regions received manual review rather than imply every pixel was reviewed.

## Test layers and non-equivalence of evidence

1. Core unit tests establish contract behavior and negative cases.
2. Compiler tests elaborate real Lean syntax and verify scope/provenance and independently written expected structure.
3. Captured legacy JSON replay tests exercise migration and emitters. They do **not** establish fresh-source extraction.
4. Migrated Lean fixture execution establishes compatibility for those fixtures. Replacing a failed expected result with newly generated output requires independent justification.
5. Whole-target fresh builds establish coverage at source scale. A cached artifact or precompiled old library must be labeled as such.
6. Native genre smoke tests exercise actual external API integration. Generic HTML embedded into an untested host is not a tested adapter.
7. Live integration tests establish host behavior beyond isolated scheduler tests.
8. Visual inspection catches clipping, typography and page/viewport issues not implied by valid TeX/HTML.
9. Independent reviews assess architecture and trust boundaries that test counts alone cannot establish.

The source projects' historical commands are inventory references, not permission to mutate their workspaces: `python3 tools/leanprint/tests/check.py`, `check_targets.py`, standalone `lake env lean` fixtures, LiveVerso `npm test`, `npm run test:browser` and `npm run test:parity`. LeanPrint must document its own runnable equivalents or read-only overlays.

## Performance protocol

Use a small semantic fixture and the fixed NavierStokes document. Record at least three cold and five warm successful repetitions when runtime cost permits; record all attempted runs and state if fewer were possible. Cold means the named cache layers were cleared in owned storage, not that shared source dependency trees were deleted. Report min/median/max plus individual samples; p95 only with adequate sample size and an explicit method. Distinguish compiler startup, elaboration, extraction, planning, transport, browser paint and total user-visible latency. Test prose-only editing during a deliberately slow later command separately from full mathematical completion.

Existing LiveVerso adapter compilation measurements (22 compilations, approximately 28.18 s at concurrency two and 48.08 s at one; warm approximately 1.15/0.92 s) are historical environment-specific context. A standalone PDF/KaTeX microbenchmark is not a new full-build baseline.

## Completion report format

Each A-ID receives `status`, `command`, `environment`, `artifact`, `observed result`, `limitations` and `reviewer` when applicable. Include failures/skips in totals. A claim of project completion requires every required gate to pass or an explicit user-authorized scope change; authoring a roadmap does not constitute such authorization.

## Mandatory remediation examples from independent review

These are regression requirements, not claims that defects remain or have been fixed. Their implementation status belongs in the validation report.

- Declaration/field/quantifier scopes must distinguish actual binder identities rather than repeated display names (A04/A07).
- Compact restricted binders must preserve references to every bound variable and source restriction, including nested occurrences (A04/A07/A13).
- Proof-valued local definitions cannot disappear if subsequent expressions depend on them; preservation must use the same logical/let abstraction as other locals (A07).
- An explicit source `(0 : ℝ)` receives the selected type marker while an inferred real zero does not; no profile-specific early return may bypass source annotation evidence (A06).
- Source-origin facts survive compact transport and legacy bridging; absent facts stay absent rather than becoming inferred “explicit” metadata (A04/A06).

## Gate-to-evidence run checklist (working-tree audit)

This checklist records where evidence can be obtained; it does not pre-approve the results. Current observed status belongs in [VALIDATION.md](VALIDATION.md) and its portable evidence record. The frozen manifest confirms 35 Lean fixtures, 250 explicit markers, eight Python files with **78** named tests, and 21 TypeScript files with 65 named tests.

| Gates | Existing evidence / best next command | Remaining evidence required |
| --- | --- | --- |
| A01–A04 | `python3 scripts/validate.py --quick --report output/acceptance/quick.json`; `lake build LeanPrint.Core.Model LeanPrint.Core.Plan LeanPrint.Core.Validate`; `lake env lean --run tests/Core.lean` | Coordinated clean checkpoint, exact source-workspace state, end-to-end imported source absence/coverage and ingress validation; static quick pass is not a full pass |
| A05 | `python3 tests/test_profiles.py`; [profile report](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/experiments/PROFILES.md) | Retain recorded registry/isolation pass; verify real selected declarations use captured callbacks and annotations through full export |
| A06–A09 | `python3 scripts/run_corpus.py --only ExplicitTypes.lean --only LocalExposure.lean --only PredicateScope.lean --only UpstreamDocument.lean` | Fresh export → bridge → both consumers; explicit/inferred type distinction, long set scope, dependent proof lets, imported repeated selections |
| A10/A12 | `python3 scripts/run_corpus.py`; `python3 scripts/capture_baseline.py --verify`; [corpus results](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/reviews/CORPUS_RESULTS.md) | All 35 fresh Lean executions, 78 original Python claims mapped/executed, host-dependent 65 TS claims mapped/executed, independent pinned kernel comparison |
| A11/A13/A14/A20 | `python3 scripts/targets.py --strict-layout --examples`; `python3 scripts/capture_baseline.py --compare-json output/targets/navier-stokes/legacy.json --target navier-stokes` (repeat comparison for all eight keys) | All eight fresh sources, reviewed parity exceptions, independently captured TeX/HTML consumed traces, reproducibility repeat, actual PDF layouts; `--reuse-exports` is only replay |
| A15 | `node --test web/test_render.ts web/test_live.ts`; `PYTHONPATH=python python3 -m unittest discover -s tests -p 'test_render.py'` | Real browser narrow/wide screenshots, overflow/JS checks, exact atom navigation and imported targets; pure consumers do not establish browser behavior |
| A16/A17 | `python3 scripts/check_native_hosts.py`; optional `python3 scripts/check_native_slides.py`; [historical adapter evidence](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/experiments/VERSO.md) | Native Manual/Blog/literate output, fallback with nonempty placeholder TeX, mixed equations, planned grouped binders/alternatives, asset scope; legacy Blueprint Reference coexistence is archived historical evidence, not a current portable check |
| A18/A19 | `node --test web/test_live.ts`; [runtime probe](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/experiments/RUNTIME.md) | Bounded cancellation-ignoring work, actual unsaved-buffer compiler/transport, stale labeling, fixed large corpus end-to-visible measurements; isolated publication gate is insufficient |
| A21/A22 | Held-out fixture, native Lean/Verso CLI smoke without Python, [Sol review](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/reviews/SOL_REVIEW.md), [core audit](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/experiments/CORE.md) | Held-out generic reuse, Verso-native production TeX/Lean CLI parity and documented optional KaTeX resolution, source/API/credit docs, independent review closure; source-level repairs require regression evidence |

Run shared Lean builds only under the coordinator's build lock/checkpoint. The final command is `python3 scripts/validate.py --full --report output/acceptance/full.json`. It expects generated targets, `output/acceptance/visual-review.json`, and the complete `output/acceptance/matrix.json`; missing prerequisites must remain blocked. Its own automated subset is not a substitute for the matrix.

Additional regression cases from the independent consumer review:

- Repeated declaration selections have different `occurrenceKey` values and different HTML/TeX targets, while retaining the same declaration identity.
- `FormulaPart`/`EquationParts` preserve a mathematical LHS and generated Lean RHS as distinct languages in every adapter.
- Fallback selection follows the presence of `leanFallback`, including when `tex` contains a nonempty legacy placeholder.
- `MathFragment` trees preserve nested/distinct navigation identities and concatenate exactly to plain formula TeX; renderer navigation never changes visible mathematical content.
- Explicit selected/rendered/fallback/unavailable/omitted inventory and source-absence reasons must reach schema 3 before claiming A04/A08/A11 complete.
- Scoped hooks are environment-owned: import A, import B, empty profile, then A again in one process must not leak callback state. Selection snapshots must preserve absence of later-added name/notation annotations.

### Native production migration gate

The latest dependency constraint supersedes any earlier implication that installing the Python wheel is the main production route. Python commands above are test orchestration and independent-oracle tools. A14/A22 additionally require building the Lean-native executable, invoking its help/export/render path without Python, rendering every required target through the optional Verso adapter and its native `Verso.Output.TeX`/public TeX callbacks, and comparing its output/consumed traces with independently specified expectations and the optional Python oracle. The native command is `lake exe leanprint-tex render PLAN.json --format pdf --output document.pdf --trace trace.json --strict-layout` from the optional Verso package; the built binary runs directly without Python. Browser JavaScript/KaTeX, an external TeX engine and optional host/Mathlib packages remain justified dependencies. Native CLI and Verso TeX pipeline evidence is required independently of Python CLI tests; the current observed results are recorded in VALIDATION.md. The core must remain Lean-only; do not satisfy the gate by introducing a second standalone TeX framework.

### Native host experiment update

[VERSO.md](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/experiments/VERSO.md) records executed Manual HTML/TeX/CSS, Blog Page/Post component rendering/CSS, standalone Slides HTML, native literate-page and source-reference extension tests. Manual/Slides browser checks observed typeset mathematics and visible fallback. These tests supply historical native A16 evidence and the documented fallback alternative allowed by A17; a complete Blog site/browser, actual Blueprint package/document build, rich docstring metadata transport and live editor are not implied. The archived `NativeBlueprintReference` exercised the old AnalysisDefs reference-document path plus public Manual extension registration; it is not a maintained current check or a claim of full upstream Verso Blueprint acceptance. Slides is a separate optional package.

### Host-bound navigation checks

The user’s current definition/term-click requirement refines A04/A15/A16/A18: test two independent render instances with different `resolveLink`/activation/preview bindings for the same semantic target; declaration and local-binder/source targets must retain context. A static binding produces an ordinary usable hyperlink without JavaScript. An interactive binding invokes only its own host callback for the precise occurrence. No binding leaves readable mathematics without an invented URL. Same-spelling distinct binders must not resolve together, and a host route change must not alter the mathematical plan. No global resolver or mathematical-spelling heuristic is permitted.

### Contract-version-2 and fallback acceptance clarification

Canonical schema3/contractVersion3 stores declarations once in ordered blocks, avoiding the duplicate flat declaration index and redundant fragment occurrence paths. It adds explicit editorial selections while preserving raw evidence. Consumers derive an index locally when needed; the decoder retains version1/version2 compatibility without replanning their editorial choices. Semantic identity/provenance are preserved. Historical whole-wire hashes are diagnostic-only: release fidelity compares actual mathematical/source presentation, reviewed named changes, inventories, logical evidence, source spans and independently captured backend traces. Serialization refactoring is not a blanket visible-output exception.

A17 explicitly permits **actual host smoke examples OR documented public-API fallback tests preserving source/math**. The executed Manual/Blog `LoadLiterate` probes and source-reference Manual extension coexistence satisfy that fallback route. The native docstring contains mathematics, exact source and typed Lean fallback before conversion. Opaque `.data` payload is dropped by those loaders, so rich navigation metadata is not claimed. Current official Blueprint requires Lean rc4 while this project pins rc2; its full package, graph/cache/site features remain untested, without turning that additional full-package check into a new A17 requirement.
