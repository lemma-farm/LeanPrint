# Independent architecture reverification

Review date: 14 October 2026. This follows [IA-01–IA-14](INITIAL_ARCHITECTURE.md). `/root/feedback` independently inspected the changes, ran the core/consumer/package checks below, and asked the original independent Astra reviewer to re-inspect extraction, source ownership, rule capture and navigation. The worktree was still changing; this is a bounded verification record, not a claim that every later edit has passed. Initial line references are retained in the original report; references below describe the rechecked implementations.

No shared `.local` Lean build output was written. The final core check froze only Model, Plan, Validate, Decode, LegacyDocument and the core test source, then compiled to one task-owned temporary output tree; the package check copied only 66,802 bytes of Python/TypeScript/configuration source into another temporary directory. All task-created temporary trees were removed. External dependency packages were reused read-only; no dependency tree was copied or rebuilt.

## Independently executed checks

| Check | Observed result | What it establishes |
| --- | --- | --- |
| Isolated direct pinned `lean -R TEMP/source -o TEMP/lib/...` for Core Model/Plan/Validate/Decode and Bridge LegacyDocument; then `lean` on frozen `tests/Core.lean` and an independent reference probe, with `LEAN_PATH=TEMP/lib` | Five modules and both test files exit 0 | Core assertions execute without importing shared build output. The reference probe verifies direct free-reference authority against a nested bound lambda in full/compact JSON. Does not exercise Mathlib extraction or inherited record export. |
| `PYTHONDONTWRITEBYTECODE=1 python3 tests/test_render.py` | Exit 0, `renderer tests passed` | Actual TeX compilation and KaTeX HTML rendering of the independent schema-3 specimen; formula traces match; empty-TeX and mixed-equation fallbacks escape correctly; repeated output occurrence keys remain distinct. |
| `node --test web/test_render.ts web/test_live.ts`, repeated after the bounded scheduler landed | 11 tests pass, zero failures/skips | Per-declaration macro dispatch, fallback, fragment identifiers and repeated occurrences; one-active/one-pending queue, uncooperative cancellation, source/envelope mismatch checks and immutable publication. The compiler callbacks are test doubles. |
| Build wheel from source-only temporary copy with `pip wheel --no-deps --no-build-isolation`; install into temporary venv; remove `PYTHONPATH`; change outside checkout; invoke `python -m leanprint render` for `tex`, `pdf`, `html` | All formats exit 0; outputs 5,162 / 119,414 / 1,472,001 bytes | Packaged HTML scripts are discoverable after installation. `KATEX_MODULE` and `KATEX_CSS` explicitly name the existing external runtime; Python installation does not install npm dependencies. |
| Independent prose-negative probe: `Plain $x^2$ and` inline code, followed by escaped `\$$x$$` | HTML initially calls math rendering for both `x^2` and `x`; Python preserves the escaped sequence literally | Basic math/code prose support exists, but display-delimiter escape behavior still diverged at the time of this probe. Owner notified. |

The first attempted `lake env lean` isolation was not accepted as final evidence: Lake prioritized its package paths, and a subsequent temporary bridge import failed. A direct-Lean retry encountered the concurrently added Decode import. The final successful check froze the complete source set above before compiling, used direct pinned Lean 4.35.0-rc2, and recorded these SHA-256 values:

| Checked source | SHA-256 |
| --- | --- |
| `LeanPrint/Core/Model.lean` | `a1f269cc6c5592281ba5949ce3dd176415ef5eb687db2190e455c2045b816465` |
| `LeanPrint/Core/Plan.lean` | `9aa9b4e84c2d6c4cd66ea7b9b8a9a4c5a612a4cf29e0a694946bbd2b7ee5508b` |
| `LeanPrint/Core/Validate.lean` | `cf001f8d17cc24b9b5c824fbd37cbc8bd93d13fb23cb7fe138aa759500c7fdcf` |
| `LeanPrint/Core/Decode.lean` | `5ab44760da002ce471a2aef4dd51150a1e6c1535eca3a6b823aa0ea996f6973a` |
| `LeanPrint/Bridge/LegacyDocument.lean` | `72f035bbc8055b6401454764207900f9ec16a86fd71d83c21bf24c0e91c670b9` |
| `tests/Core.lean` | `09866daf0768da855671a29bab1f1df903f9f1779dcd9d834836d381593959ef` |

An attempted independent Chromium layout check initially failed because the browser executable could not load `libnspr4.so`. Using the runtime owner's existing `.local/browser-libs` search path, the reviewer later independently executed the real Chromium joined-scope probe and repeated it with the actual planner's outer `compactBody=false, joinNextScope=true` combination. Both passed: at 1200px the two headers and conclusion all had y=205; at 360px they had y=205/233/260, with scroll widths equal to viewport widths and no KaTeX errors. No new system/browser dependency was installed by this review. Whole-document visual acceptance remains separate.

The user has since required minimal production dependencies and Lean-native export/TeX generation wherever reasonable. The successful **interim Python** wheel check does not establish the new native-CLI acceptance gate. Python remains a permissible reference/test oracle.

## Disposition of each initial finding

### IA-01 — Static repair; actual mathematical printer verification pending

`Mathematics.lean` now retains actual instance evidence and distinguishes nonambient full norm/enorm applications. The independent Astra recheck found a second bypass in `BasicStructures.lean:224`: a partial norm application could still become `‖·‖`, reached through `vendor/LeanTeX/Builtins.lean:175–180`'s prefix retry. This was reported immediately. The updated `BasicStructures.lean:224–232` now checks the actual instance and prints an instance-labeled operator for a nonambient norm. `Export.lean` retains instance arguments in compact and full evidence.

Both identified source paths are now repaired statically. Closure still requires final `latexPP`, not direct invocation of the repaired rule, on two explicit real norms through full/compact extraction and actual outputs. The compiler owner reported that test was pending profile compilation. Do not infer instance fidelity from a generic norm screenshot or only preserved JSON.

### IA-02 — Static repair; independent full-pipeline cases pending

The initial real-type suppression was removed. Astra then identified a remaining branch that stripped explicitly marked `NNReal.toReal`, `ENNReal.ofNNReal` and `WithTop.some`. That branch has also been removed; the current `Mathematics.lean:1327–1329` directs all authored type/coercion metadata to the shared LeanTeX rule.

The original real-zero and explicit-coercion defects are no longer present at their source sites. Paired explicit/inferred values and `(↑r : ℝ)` still need independently observed compiler → plan → both-output results. Older copied tests intentionally expected hidden real annotation display and cannot supply the new oracle unchanged.

### IA-03 — Pure bridge correction verified; actual extraction comparison pending

The exporter now obtains free references before argument compaction. Astra's recheck found that the legacy bridge still recursively unioned nested references, falsely making the bound `x` in `F (fun x => x)` free in full mode while compact mode did not. The current `Bridge/LegacyDocument.lean:26–32` returns the authoritative direct `references` array immediately, fixing that residual at the identified site.

An independent isolated Lean probe constructed full JSON for `F (fun x => x)` with direct references `[]` and a nested `bound-x` body, then compact JSON without that subtree. Both returned `[]`; a direct `outer-y` reference was retained without the nested bound variable. These assertions passed against the frozen bridge above. Actual expression extraction of the lambda argument remains pending. The recursive fallback at lines 33–46 still applies to historical JSON lacking a direct array; that fallback must not be represented as complete binding evidence for arbitrary old payloads.

### IA-04 — Original ID omissions repaired statically; extraction cases unverified

Fresh IDs are now emitted for predicate scopes, destructuring, lets and the separately discovered long-definition/set scope. The logical bridge retains predicate IDs and original grouped sources. These changes address the original omission rather than inventing identity from display names.

No independent new extraction of dependent lets, nested destructuring and long set-builder scopes was executed during this recheck. Pure core tests are not substitutes for those exporter paths. Status therefore remains static repair, not end-to-end closure.

### IA-05 — Core telescope repair verified; inherited/extracted integration pending

`Core.Model.Field.binderId` separates a local telescope identity from the projection ID. `Core.Validate.validateFields` validates a field type in the current scope, introduces the actual field binder, then validates its display. `validateDeclaration` extends through parent fields before own fields and validates grouped presentations against the resulting scope.

The independent isolated core execution passed the positive `{n : Nat; v : Fin n}` and reversed-order rejection in `tests/Core.lean:78–87`. This verifies the original core representation/validator correction. Actual extracted dependent and inherited records through the bridge remain unverified here.

### IA-06 — Repaired and independently verified at the core boundary

`Core.Plan.bindingUses`, `logicalUses` and the `.letBindings` branch now retain a proof/instance binding when referenced by the body or another binding. The planner keeps mixed mathematical/source equation operands structurally separate. The independently compiled `tests/Core.lean:69–75` confirms a used proof `h` remains as `h := proof` instead of becoming unbound.

This closes the original unconditional proof-let deletion finding. It relies on the supplied reference evidence being complete; IA-03 governs that upstream requirement.

### IA-07 — Macro transfer repaired; consumer scope verified; extraction parity pending

`Bridge.Legacy.declaration` now reads each declaration's `htmlMacros`, the core retains them, and `web/render.ts:138–143` installs a fresh declaration-local map. Each individual formula receives a copy, preventing KaTeX mutations from leaking. The independently executed node test checks two declarations and proves their macro definitions do not leak. The real TeX/KaTeX specimen also exercises a custom macro.

The original dropped-map defect is repaired. Full compiler capture of a locally overridden macro into independently produced PDF/HTML artifacts was not executed here; a consumer-level synthetic map test cannot prove that selection-time asset capture is complete.

### IA-08 — Static repair landed; upstream dispatcher-capture execution pending

The exact late-`tex_name` defect is repaired by annotation snapshots; named profile hooks, views, local notation and field names are captured. Astra's recheck then identified missing `LeanTeX.latexPPAttribute` and `latexPPAppAttribute`, which the final-environment dispatcher still consulted. The owner was notified.

A further repair landed during the final inspection: `vendor/LeanTeX/Basic.lean:129–165` defines `PrinterSnapshot`, captures active keyed registrations with erased entries filtered, and reconstructs the two registries from checked declarations. `Export.lean:621,671,698,709` now stores the snapshot at selection and restores it before printing. This addresses the identified omission statically. A selected theorem followed by a later `latex_pp_const_rule`/`latex_pp_app` registration still needs an independently executed regression; the existing annotation-only test does not establish that behavior or preservation of priority/tie/erase semantics.

### IA-09 — Source-ownership split repaired statically; two-module execution pending

`Source.lean:45–52` now has persistent `authoredSpans`, populated alongside local `sourceEntries` at line 77. `Export.lean:679–682` resolves selected declarations through the persistent registry. Local reference export still uses local entries, avoiding accidental inclusion of all imports. The core also now distinguishes owner/source-absence metadata.

This addresses the original architecture defect. A newly compiled two-module fixture must still prove that explicit imported selection keeps exact bytes/ranges and unrelated imports remain absent from reference output. No such independent execution was found or run in this recheck.

### IA-10 — Open end-to-end: actual binder navigation and concrete live host absent

The typed model now has `MathFragment`, per-target IDs, mixed equation pieces and occurrence keys. HTML validates fragment/TeX agreement, generates constrained KaTeX markers and exposes an event adapter. Synthetic distinct-target tests pass.

Actual extraction still has a material limitation: `vendor/LeanTeX/Basic.lean:273–283` encodes constant names, but gives all local-variable/literal ownership boundaries ID `"0"`. `Bridge/Navigation.lean:44` creates targets containing only `{id}` rather than a declaration/source resolution. Hand-authored IDs in `tests/Core.lean` and the browser probe establish plumbing, not real shadowed Lean-binder navigation. The bridge also parses printer-owned hidden TeX markers; direct structured ownership emission remains a migration obligation.

The live helper has improved since the first recheck: `web/live.ts` now bounds work to one active/one pending request and checks source hashes and compiler envelopes. Eleven independent node tests pass. Nevertheless it still depends on an abstract compiler callback. No concrete host was located that joins unsaved Lean source → elaboration/snapshot → extraction → canonical plan → visible rendering → source navigation. There is no independently exercised stale-view UI or real Lean host. A18 and integrated hover cannot be marked complete from fake-promise tests or static Verso outputs.

### IA-11 — Interim Python packaging defect repaired and independently verified

`pyproject.toml` now installs the web assets under `share/leanprint/web`; the CLI searches installed-prefix paths as well as the checkout. The isolated installed-wheel smoke succeeded outside the repository with all formats, no injected checkout `PYTHONPATH`, and explicit documented external KaTeX paths.

This closes the original missing-packaged-script defect. It does not claim npm dependencies are installed by pip, nor establish the later Lean-native CLI requirement. The standard external Node/KaTeX setup and missing-runtime diagnostic should remain documented.

### IA-12 — Repaired and independently verified in Python/TypeScript consumers

Both consumers now select an explicit `leanFallback` without demanding mathematical TeX first. The executed real renderer smoke and node tests preserve hostile markup-like text as escaped source; Unicode survives. Mixed equations retain math on the left and generated Lean on the right.

This closes the original fallback-ordering defect for these consumers. Native Lean/Verso fallback behavior has separate acceptance tests and is not inferred from this result.

### IA-13 — Repaired and independently verified on the targeted layout case

The HTML consumer now reads `compactBody`, `joinNextScope` and `inlineCandidate`. The first CSS repair still left alternating quantifiers in separate blocks; that residual was reported and corrected with a joined flex layout that exposes nested content to the common row.

The reviewer independently ran `experiments/runtime/joined_scope_probe.mjs` using existing browser libraries, then repeated the probe from an in-memory source variant with outer `compactBody=false` (the actual planner behavior), leaving `joinNextScope=true`. Both runs observed one line at 1200px (all y=205) and wrapping at 360px (y=205/233/260), with no document overflow or KaTeX errors. This closes the identified ignored-hint/short-chain defect. It does not establish every legacy target's page quality.

### IA-14 — Repaired and independently verified for the reported prose cases

`web/render.ts` now recognizes explicit math delimiters and inline code for prose. The independent negative probe found a real residual: escaped `\$$x$$` initially became mathematics in HTML while Python kept it literal. The HTML regex has now gained the matching escape guard.

After that change the reviewer independently reran all five renderer node tests and `python3 tests/test_render.py`; both pass, including the paired escaped-delimiter negative assertions. This closes the original plain-text HTML defect and the identified escape mismatch. It does not claim a full Markdown/Verso prose parser.

## Additional package architecture observation

During review, root and optional profile packages all declared a `LeanPrint` Lake library target, and the Mathlib profile used an unverified `v4.35.0-rc2` revision. The compiler owner corrected the Mathlib target to `LeanPrintMathlib` and pinned the existing tested Mathlib revision `065356127b1dc0016f66b7283ce0ce2c4055aa55`. These configuration changes were inspected without downloading or building a second dependency tree. A clean external consumer's package-resolution smoke remains separate from the custom in-workspace builder.

## Release implication

Verified pure core and interim consumer repairs are meaningful progress. They do not establish all-target fidelity, fresh corpus regeneration, all Verso genres, pixel-quality acceptance, native-CLI completeness or the concrete live host. The remaining open and execution-unverified items must stay visible in the acceptance report; pass counts from lower-level helpers must not replace those obligations.
