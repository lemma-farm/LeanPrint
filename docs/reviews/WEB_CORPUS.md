# LiveVerso TypeScript corpus migration

This ledger maps the 65 named tests counted by the frozen corpus manifest. It does not claim that the original extension suite ran or that a mapped test has identical scope. The original source and hashes remain in `tests/corpus/liveverso`. The table names every counted test, including tests that the old extension skipped when its project was absent.

`node --test tests/test_legacy_web.mjs` executes independent shared-plan, live-boundary, reference, fallback, document-order, installed KaTeX, and actual narrow/wide Chromium checks. `node --test web/tests/render.test.ts web/tests/live.test.ts` supplies current renderer and scheduler unit checks. `python3 scripts/validate.py --full` requires fresh exported target artifacts and TeX/HTML traces; until those outputs exist, compiler-dependent rows remain open.

## Disposition codes

| Code | Status and replacement mechanism | Evidence / remaining limit |
| --- | --- | --- |
| `W-SCOPE` | Direct portable port: the renderer consumes canonical scope/binder/group nodes without inferring Lean connectives. | `tests/test_legacy_web.mjs` nested-scope and identity checks; `web/tests/render.test.ts`. Fresh compiler scope formation remains `P-COMPILER`. |
| `W-FALLBACK` | Direct portable port: unknown Lean text stays visible and HTML escaped; unresolved math without fallback fails. | `tests/test_legacy_web.mjs` fallback and Chromium checks; native CLI and shared HTML fallback acceptance gates. KdV extraction remains `P-COMPILER`. |
| `W-MACRO` | Direct portable port: declaration macros override only their own output; TeX and KaTeX command failures remain explicit. | `tests/test_legacy_web.mjs` macro check; `web/tests/render.test.ts`; actual source notation rules remain `P-COMPILER`. |
| `W-DOC` | Direct portable port: ordered sections, prose, repeated imported occurrences, and description placement are plan data. | `tests/test_legacy_web.mjs` document-order and browser checks. Old VS Code patch lifecycle is `S-HOST`. |
| `W-PROSE` | Direct portable port: authored inline/display math, code and escaped delimiters are rendered in prose. | `web/tests/render.test.ts` escaped-delimiter test; `tests/test_legacy_web.mjs` prose check. Verso grammar itself is `S-NATIVE`. |
| `W-NAV` | Direct portable port: structured reference fragments keep IDs distinct and reject invalid IDs. | `tests/test_legacy_web.mjs` reference check; `web/navigation.ts`; compiler-resolved owners and interactive hover still need `P-COMPILER`/A15. |
| `W-LIVE` | Direct portable port: immutable source snapshots, request hash, bounded queue, stale suppression and invalidation. | `tests/test_legacy_web.mjs` live check; `web/tests/live.test.ts`. It does not claim Lean subprocess interruption. |
| `B-STATIC` | Direct static-browser port: actual KaTeX HTML is checked in Chromium at 680 and 1440 px, including scope visibility, fallback safety, and no page overflow. | `tests/test_legacy_web.mjs` Chromium check. Specific long-equation wrapping and every old VS Code UI control remain unproven. |
| `I-WHEEL` | Superseded extension first-run setup: packaged renderer assets and optional runtime dependencies are checked in an isolated wheel install. | Historical wheel-install checks (retired with the Python CLI on 2026-10-22). Current native file-CLI checks and browser package typing cover installation boundaries; Lean/Verso package setup remains A16. |
| `P-COMPILER` | Executable but blocked on fresh Lean output: the assertion concerns elaboration, notation, source ownership, target formulas, or `#render` selection before web rendering. | `scripts/run_corpus.py`, `tests/test_legacy_behaviors.py`, and `scripts/validate.py --full`; the requirement is open until their current-source artifacts pass. |
| `S-NATIVE` | Superseded custom LiveVerso parser/manual pipeline: LeanPrint uses public upstream Verso adapters instead of copying its grammar or dispatcher. | `packages/verso/tests/NativeManual.lean` and A16/A17 native smoke are required; old parser recovery/footnote behavior is not credited to the static renderer. |
| `S-HOST` | Superseded VS Code preview/LSP protocol and DOM patch controls: current boundary is `web/live.ts` plus explicit host adapter; static HTML has no editor message bus. | `W-LIVE` tests the portable stale/queue contract. Cancellation of Lean work and any new host UI still require A18 integration. |
| `S-PERF` | Superseded benchmark scope: old parse/DOM/cache timings are not comparable to the new compiler-plan-render pipeline. | A19 requires fixed source hashes, cold/warm stage times and end-to-visible measurements; no performance pass is inferred. |

## Counted tests

| Frozen test | Exact original title | Disposition |
| --- | --- | --- |
| `tests/backend.test.ts#1` | upstream parser and renderer preserve Verso semantics, math, lists and references | `S-NATIVE` |
| `tests/backend.test.ts#2` | semantic code is never executed on the fast path and pending status is explicit | `S-NATIVE` |
| `tests/backend.test.ts#3` | unfinished roles recover locally and preserve later paragraphs | `S-NATIVE` |
| `tests/backend.test.ts#4` | footnotes, definition lists, images and UTF-8 spans use the upstream grammar | `S-NATIVE` |
| `tests/browser.spec.ts#1` | renders math and exact Verso emphasis, recovers errors, and rejects script injection | `S-NATIVE` |
| `tests/browser.spec.ts#2` | preserves scroll anchors and expanded notes while prose changes before slow code | `S-HOST` |
| `tests/browser.spec.ts#3` | source navigation and full-render controls send bounded messages | `S-HOST` |
| `tests/browser.spec.ts#4` | long-document browser patch benchmark | `S-PERF` |
| `tests/browser.spec.ts#5` | LeanTeX switching retains math DOM and rejects obsolete semantic patches | `S-HOST` |
| `tests/browser.spec.ts#6` | long semantic equations wrap at KaTeX break points without changing their TeX | `B-STATIC` |
| `tests/browser.spec.ts#7` | structure fields share a line when they fit and reflow without changing mathematics | `B-STATIC` |
| `tests/browser.spec.ts#8` | LaTeX ensuremath annotations render inside field formulas and notation previews | `W-MACRO` |
| `tests/browser.spec.ts#9` | Lean fallback is readable monospace and keeps surrounding mathematics | `W-FALLBACK` |
| `tests/browser.spec.ts#10` | whole Lean fallbacks preserve literal source and wrap at narrow widths | `W-FALLBACK` |
| `tests/browser.spec.ts#11` | short quantifiers share a line; wrapped and nested bodies have scope guides | `W-SCOPE` |
| `tests/browser.spec.ts#12` | semantic references support safe hover, click and keyboard navigation, and reject stale data | `W-NAV` |
| `tests/browser.spec.ts#13` | preview timing includes slow semantics and clears on edits and refresh | `S-HOST` |
| `tests/browser.spec.ts#14` | whole document interleaves prose and mathematics, rejects stale updates and keeps sections scrollable | `W-DOC` |
| `tests/browser.spec.ts#15` | local math variables block enclosing references and hover highlights only the pointed symbol | `W-NAV` |
| `tests/browser.spec.ts#16` | declaration descriptions follow their titles in both views and survive renderer switches | `W-DOC` |
| `tests/browser.spec.ts#17` | whole document removes nested field sections and ignores stale removal | `S-HOST` |
| `tests/browser.spec.ts#18` | shared declaration macros reach KaTeX without leaking to other declarations | `W-MACRO` |
| `tests/destructuring.test.ts#1` | PDF, live preview, snapshot and refresh share native record destructuring | `P-COMPILER` |
| `tests/documents.test.ts#1` | Lean container lexer ignores comments and string literals, supports nested comments and Unicode | `S-NATIVE` |
| `tests/documents.test.ts#2` | auto syntax mode respects module overrides and namespace scope | `S-NATIVE` |
| `tests/documents.test.ts#3` | manuals consume the rest of the file, including Lean doc comments in examples | `S-NATIVE` |
| `tests/documents.test.ts#4` | normalization preserves line numbers and nested indentation | `S-NATIVE` |
| `tests/documents.test.ts#5` | incomplete doc comments remain previewable | `S-NATIVE` |
| `tests/documents.test.ts#6` | full render import preserves Lean module header and escaped output filenames | `S-NATIVE` |
| `tests/documents.test.ts#7` | checked declaration ranges own field docs, not adjacent declarations or module prose | `P-COMPILER` |
| `tests/documents.test.ts#8` | indexed source positions preserve LSP UTF-16 columns and line boundaries | `P-COMPILER` |
| `tests/documents.test.ts#9` | indexed ownership matches literal source ranges, including multiline docs and changed snapshots | `P-COMPILER` |
| `tests/fallback.test.ts#1` | KdV and unknown expressions retain readable Lean fallback alongside mathematical rendering | `W-FALLBACK` |
| `tests/fullRender.test.ts#1` | native full Verso render: Core / Standalone | `S-NATIVE` |
| `tests/leanprint.test.ts#1` | incremental Lean edits preserve UTF-16 ranges and unchanged prefixes | `S-HOST` |
| `tests/leanprint.test.ts#2` | LeanPrint browser layout preserves logical scope and rejects unsupported mathematics | `W-SCOPE` |
| `tests/leanprint.test.ts#3` | bounded quantifiers retain other hypotheses and distinguish variable identities | `P-COMPILER` |
| `tests/leanprint.test.ts#4` | ensuremath works in nested authored templates without hiding unsupported commands | `W-MACRO` |
| `tests/leanprint.test.ts#5` | parameter and hypothesis groups preserve dependent binder order | `W-SCOPE` |
| `tests/leanprint.test.ts#6` | actual CKN declarations export through incremental Lean and all formulas typeset | `P-COMPILER` |
| `tests/leanprint.test.ts#7` | simple binder restrictions compact generically without moving dependent proofs or other variables | `P-COMPILER` |
| `tests/leanprint.test.ts#8` | explicitly typed bounds compact without inventing annotations or reversing relations | `P-COMPILER` |
| `tests/leanprint.test.ts#9` | inheritance shows expandable parent fields separately from additional conditions | `P-COMPILER` |
| `tests/leanprint.test.ts#10` | domain-supplied scopes retain conjunctions and inner quantifier boundaries | `W-SCOPE` |
| `tests/leanprint.test.ts#11` | canonical logical layout controls the HTML instead of backend reconstruction | `W-SCOPE` |
| `tests/lsp.test.ts#1` | superseded RPC cancels promptly without blocking a newer request | `S-HOST` |
| `tests/markdown.test.ts#1` | PDF-style explicit math in descriptions preserves TeX and literal code | `W-PROSE` |
| `tests/navigation.test.ts#1` | interactive wrappers preserve nested TeX grouping and literal braces | `W-NAV` |
| `tests/navigation.test.ts#2` | rendered references resolve local, private, field and imported declarations through Lean | `P-COMPILER` |
| `tests/notation.test.ts#1` | documented commands and titled sections preserve identity and scope in live and full rendering | `P-COMPILER` |
| `tests/parameter-names.test.ts#1` | declaration-local names agree across PDF/live/bundled printers and follow variable identities | `P-COMPILER` |
| `tests/performance.test.ts#1` | shared local exposure agrees with the eager registry and preserves PDF selection | `P-COMPILER` |
| `tests/performance.test.ts#2` | cancelling a native Lean render waiting for elaboration releases navigation | `S-HOST` |
| `tests/performance.test.ts#3` | cancelling a native render interrupts printing already running inside Lean | `S-HOST` |
| `tests/performance.test.ts#4` | snapshot cache survives later edits but invalidates changed declarations and notation | `S-HOST` |
| `tests/performance.test.ts#5` | a long document retains small checked declarations within the bounded cache | `S-PERF` |
| `tests/performance.test.ts#6` | compact presentation preserves every displayed formula on Coarse De Giorgi, CKN and KdV | `P-COMPILER` |
| `tests/render-command.test.ts#1` | #render regions ignore strings and comments and retain repeated inclusions | `P-COMPILER` |
| `tests/render-command.test.ts#2` | #render shares imported declaration selection, titles, and order with PDF export | `P-COMPILER` |
| `tests/runtime.test.ts#1` | first-run setup repairs interrupted builds and rebuilds changed bundled sources | `I-WHEEL` |
| `tests/runtime.test.ts#2` | environment discovery uses concurrent probes and preserves project resolution and toolchain checks | `I-WHEEL` |
| `tests/scheduler.test.ts#1` | drops stale results even during the debounce window, and bounds the queue | `W-LIVE` |
| `tests/scheduler.test.ts#2` | disposal and file switches prevent late publication | `W-LIVE` |
| `tests/semanticRuntime.test.ts#1` | adapter builds share dependencies, bound concurrency and invalidate transitive imports | `S-NATIVE` |
| `tests/startup.test.ts#1` | native import invalidation and field-first declaration ownership | `P-COMPILER` |

`shared-printer.test.ts` contains a conditional parity test but has manifest `assertionCount: 0`; it is not counted among the 65. Its PDF/live plan-consumption claim maps to `scripts/validate.py --full` trace equality (`P-COMPILER`), and it must not be treated as a pass from this ledger. The parameterized `fullRender.test.ts` call expands to Core and Standalone runs in the original extension; the frozen manifest counts that source call as one named test.

## Observed result

As of this mapping, the new portable web test passes its shared-plan, live-boundary and Chromium assertions in this workspace. The frozen extension tests were read but not executed, because their relative imports point to LiveVerso extension modules and many require an editor/backend project. Native Verso integration, fresh-target parity, target-specific formulas, source ownership and new performance evidence retain their separate acceptance gates.
