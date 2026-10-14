# Independent architecture reverification

**Current disposition:** use the latest checkpoint below. The later historical checkpoint preserves earlier evidence; its then-open descriptions do not describe the current structured printer or concrete host.

Review date: 14 October 2026. This follows [IA-01–IA-14](INITIAL_ARCHITECTURE.md). `/root/feedback` independently inspected the changes, ran the core/consumer/package checks below, and asked the original independent Astra reviewer to re-inspect extraction, source ownership, rule capture and navigation. The worktree was still changing; this is a bounded verification record, not a claim that every later edit has passed. Initial line references are retained in the original report; references below describe the rechecked implementations.

No shared `.local` Lean build output was written. The final core check froze only Model, Plan, Validate, Decode, LegacyDocument and the core test source, then compiled to one task-owned temporary output tree; the package check copied only 66,802 bytes of Python/TypeScript/configuration source into another temporary directory. All task-created temporary trees were removed. External dependency packages were reused read-only; no dependency tree was copied or rebuilt.

## Latest checkpoint: structured printer and concrete host

The resumed review inspected uncommitted changes on `codex/initial-architecture`, based on `f8fa5005ff13d2756a87512b6150e92075e4d8d6`. This reviewer used the `referee-lean-library` global rubric and deterministic inventory, read the current implementation, and executed the checks below independently. Shared artifacts were supplied by the compiler owner's checkpoint and used read-only. No project/dependency rebuild was launched. Source-only printer/provenance fixtures and one tiny live-test import were compiled into automatically removed temporary directories. Concurrent source edits mean these results identify bounded checks, not an immutable release candidate.

### Independently executed at this checkpoint

| Check | Observed result | Scope and limit |
| --- | --- | --- |
| `node --test web/test_render.ts web/test_live.ts` | 18 pass initially; 19 pass after nested-link repair; zero failures/skips | Actual current projection and bounded transport; compiler callbacks in these tests remain doubles. |
| `node --test web/test_live_integration.ts` | 1 passes, 8.45 seconds | Actual Lean stdin consumes unsaved source; obsolete real response suppressed; pretty/reference profile switch; imported artifact change rejected; real elaboration-error recovery; source disk file untouched. This is elapsed test time, not a responsiveness benchmark. Its publication callback records JSON rather than mounting a browser. |
| `tests/printer_structure/verify_integration.py`, executed in memory with only its result-file write removed | 49 assertions, 22 actual extracted formulas | Fresh compiler-produced plan checks distinct same-spelled constants, repeated/shadowed locals, literal ownership boundaries, pair/nested pattern identities, renamed binders, late expression/application dispatcher snapshots, typed fallback and exact fragment-to-TeX reconstruction. This reviewer reran assertions, not the source export. |
| `python3 tests/test_heldout.py`, bytecode disabled and external KaTeX configured | Pass | Fresh held-out local source byte spans, dependent field identity, repeated selection anchors, plan/TeX/HTML traversal and fallback; imported `Nat.add_comm` has honest source absence plus module owner. TeX here is the Python oracle, not native CLI. |
| Chromium `experiments/runtime/host_mount_probe.mjs` against fresh held-out plan and built runtime | Pass | Three real mounts; independently extracted binder `_uniq.687`; two distinct host URLs and inert default; four callbacks; two keyboard activations; shared stylesheet; stale disposal safe. This is actual extracted identity through browser event routing. |
| Temporary final-`latexPP` probe importing current `LeanPrint.Presentation` | Norm and authored-annotation cases pass; custom inner-product case fails | Different explicit Real norms print distinct labels in full and partial applications; ambient norm prints absolute-value bars. Explicit Real zero prints `0_{(\mathbb R)}` while inferred zero prints `0`; explicit NNReal coercions to Real/ENNReal retain target annotations. Custom inner products still collapse, detailed below. This check exercises the final dispatcher, not just one rule. |
| Temporary two-module captured-source probe | Pass | Module A captures `@[tex] theorem foo` and unrelated theorem; module B imports A and selects only `foo`. Output preserves exact file and UTF-8 span `[47,90)` whose text equals the original bytes. B's reference document is empty, so imports do not leak into local reference selection. |
| Chromium negative nested-link probe, followed by repaired `experiments/runtime/nested_link_probe.mjs` | Failure reproduced before repair; repair passes | Previously nested links erased equality/operator ownership. Repaired browser output has `x=x`, `f(x)`, zero nested anchors, equality `/1`, both variable links `/2`, closing parenthesis `/3`, callbacks `1,2,3`, no KaTeX errors. |

The source-level printer outputs observed were:

```text
normA-full:   \operatorname{norm}_{\LeanCode{normA}}(2_{(\mathbb R)})
normB-full:   \operatorname{norm}_{\LeanCode{normB}}(2_{(\mathbb R)})
normA-prefix: \operatorname{norm}_{\LeanCode{normA}}
normB-prefix: \operatorname{norm}_{\LeanCode{normB}}
canonical:   (x : \mathbb R) \mapsto \lvert x\rvert
explicit:    (x : \mathbb R) \mapsto x = 0_{(\mathbb R)}
inferred:    (x : \mathbb R) \mapsto x = 0
NNReal→Real: (x : \mathbb R_{\geq0}) \mapsto x_{(\mathbb R)}
NNReal→ENNReal: (x : \mathbb R_{\geq0}) \mapsto x_{([0,\infty])}
```

### Current dispositions of IA-01–IA-14

| Finding | Current disposition |
| --- | --- |
| IA-01 | Identified norm full/prefix defect independently repaired at the final-printer boundary. Broader instance fidelity remains **open** because of G-01 below; full/compact export and both-output norm parity were not independently rerun here. |
| IA-02 | Explicit Real annotation and NNReal coercion repairs independently verified through final printer. Restricted-binder and complete output parity remain separate gates. |
| IA-03 | Prior isolated bridge free-reference correction remains verified. Current extracted local/shadowed/pattern fixture passes; arbitrary full-vs-compact nested-lambda extraction is not independently covered by that fixture. |
| IA-04 | Actual pair and nested-pattern identities pass the extracted-plan assertions. Other long set-builder, predicate and dependent-let branches have source repairs but no new independent execution here. |
| IA-05 | Actual held-out dependent record `count : Nat; pick : Fin (count + 1)` retains the prior field's binder reference. Core positive/negative telescope checks previously passed. Inherited record integration remains outside this checkpoint. |
| IA-06 | Prior independently executed core proof-let repair remains verified. |
| IA-07 | Declaration-local macro consumer tests pass again. Full selection-time macro conflict through both actual compiler outputs remains unverified here. |
| IA-08 | Actual earlier/later expression and application rules retain different selected typography with the same semantic targets; extracted-plan assertions independently pass. This closes the demonstrated late-dispatch defect. Full priority/tie/erase behavior is not inferred from this fixture alone. |
| IA-09 | Two-module exact captured-source inclusion and local-only reference output independently pass. Honest absence/module ownership also passes held-out test. |
| IA-10 | Original flat-contract and missing-local-identity defects repaired. Actual printer fragments, extracted binder browser routing, concrete unsaved compiler and bounded publication separately pass. One combined real unsaved-edit→browser→source-preview UI acceptance and latency benchmarking remain separate obligations. |
| IA-11 | Interim Python installed-wheel repair remains verified historically. Production is now native Lean/Verso TeX/PDF; current native CLI checks belong to the integration owner, not this review's executed evidence. |
| IA-12 | Typed fragment fallback survives actual extracted-plan tests and held-out TeX/HTML consumers. Native Verso fallback is present statically; independent native CLI execution is not claimed here. |
| IA-13 | Prior narrow/wide Chromium joined-scope repair remains verified. No new claim about whole-corpus geometry. |
| IA-14 | Current web escaped-delimiter tests pass; earlier paired Python/HTML checks remain evidence for those cases. |

### Fresh findings and repair dispositions

**G-01 [P1] OPEN — noncanonical inner-product dictionaries disappear.** `packages/mathlib/LeanPrint/Mathematics.lean:646` (`Inner.inner` branch) checks only the scalar field and prints a dot product. The independently executed final printer accepts these Lean definitions:

```lean
noncomputable def innerA : Inner ℝ ℝ := ⟨fun _ _ => 1⟩
noncomputable def innerB : Inner ℝ ℝ := ⟨fun _ _ => 2⟩
-- Print each with the final LeanTeX.run_latexPP dispatcher:
@Inner.inner ℝ ℝ innerA (2 : ℝ) (3 : ℝ)
@Inner.inner ℝ ℝ innerB (2 : ℝ) (3 : ℝ)
```

Both become `2_{(\mathbb R)}\cdot 3_{(\mathbb R)}`, although their values are 1 and 2. The same class of defect as IA-01 therefore persists beyond norms. The compiler and profile owners were notified. Required abstraction: make hidden-dictionary compatibility part of any rule that claims ordinary mathematical notation, and retain a distinct instance or explicit generated fallback otherwise. Check full and partial application retry paths, with a canonical positive case and noncanonical negative cases. No universal fidelity claim follows from fixing one constructor.

**G-02 [P2] REPAIRED AND INDEPENDENTLY VERIFIED AT THE CALLBACK BOUNDARY — generic Verso assumption duplicates its premise.** At discovery, `packages/verso/LeanPrintVerso/Generic.lean:85–90` emitted both `bindings.map bindingBlock` and recursively planned `premises`. For a proof binding the planned formula already equals the premise type, so native generic projection printed the proposition twice (often once flat and once expanded), unlike the shared plan's other consumers. The owner confirmed and removed the summary render; current source retains binding IDs in the plan while rendering premises once. `packages/verso/tests/NativeManual.lean:81–101` adds a focused callback assertion. This reviewer independently compiled that focused assertion in a temporary source-only file against the owner-confirmed fresh Generic artifact. It exits 0, checks exactly one `P` math block and five total blocks, and writes no shared output. This closes the duplicate-node defect; whole-document visual quality is a separate check.

**G-03 [P2] REPAIRED AND INDEPENDENTLY VERIFIED FOR REPORTED CASE — nested links destroy operator ownership.** Initial `web/render.ts:58–62` wrapped both parent and child references in `\href`. Chromium repaired the resulting nested anchors by making the parent Eq marker empty and leaving `=` without any target; `f(x)` lost the closing parenthesis's parent ownership. The repaired `referenceTex` keeps parent markers and links independently parseable owned text regions. The actual browser regression passes as recorded above. Current source deliberately leaves command/brace text segments unlinked when they contain nested ownership boundaries; semantic markers/callbacks remain. Therefore the fix establishes the tested links and preserved identity, not automatic hyperlinks for every TeX operator returned by a host resolver.

### Architecture assessment and remaining limits

- **Dependency direction is appropriate:** root core imports Lean only; vendored printer depends on Lean; Mathlib/Analysis profiles and document packages are optional; native TeX uses Verso's representation; browser runtime has only KaTeX as a production npm dependency. Python is a test/migration oracle. Optional package target names and pinned Mathlib revision are repaired statically; an outside-checkout Lake consumer check is separate evidence.
- **Keep the structured printer seam:** `vendor/LeanTeX/Defs.lean` now has compositional `Tex.reference`, expression/literal ownership boundaries and typed fallback; `LeanPrint/Export.lean:70–86` converts directly to `MathFragment`. The old marker decoder is historical ingress, not the current compiler path. Do not restore backend semantic inference or terminalize operands early. The old “all locals ID 0” report is obsolete.
- **Keep semantic target and occurrence identity separate:** repeated references to one local share its actual FVar-derived target; shadowed locals differ. Document `occurrenceKey` and formula paths distinguish repeated selections. Hosts receive these identities and decide destinations; the package must not fabricate exact local source spans.
- **Presentation environment is now captured:** scoped hook declarations, annotation maps, notation/views and upstream printer dispatchers are selected with immutable snapshots. The real late-rule regression now passes. New mutable or final-environment registries would reintroduce IA-08.
- **Live host limits are explicit:** `web/lean-compiler.ts:102–116` is a concrete whole-document stdin adapter. It requires a complete caller-supplied transitive dependency identity and supports only `selectionKey: "document"`; it does not automatically enforce permitted import sets. It starts a fresh compiler process per edit. Do not describe this as an incremental editor server or claim responsiveness from the integration test's duration.
- **Typed evidence has a trust boundary:** Core validates supplied scope/identity/span structure, not equivalence of arbitrary handwritten TeX to Lean terms. Profile matching, hidden dictionaries and captured source intent remain compiler responsibilities. G-01 is a concrete failure at that boundary.
- **No speculative restructuring:** keep the core/optional-profile/public-Verso seams and legacy ingress during migration. No proof-golf or Mathlib theorem replacement is justified by this presentation audit. Prioritize semantic rule compatibility and independent acceptance over abstraction churn.

A whole-target fidelity run, native CLI validation, fresh corpus regeneration, all selected genre output checks and complete live visual acceptance remain owned gates. This review does not substitute its lower-level successes for those outcomes.

## Final read-only follow-up after `f8fa500`

The shared target build was active, so this follow-up performed no Lean compilation or build. The current worktree adds `ambientPresentationInstance`, `nonAmbientPresentationInstances`, typed generated dictionary labels and instance-qualified operator construction in `packages/mathlib/LeanPrint/Mathematics.lean:156–186`. Inner full/partial/bare applications, distance, absolute value, metric balls and interval profiles use the shared check; norms now reuse it. `tests/profiles/InstanceFidelity.lean` supplies kernel value checks, canonical positive cases, distinct inner/distance/norm cases, full/prefix coverage and typed fallback assertions. The profile owner subsequently reported that `lean tests/profiles/InstanceFidelity.lean` passed against rebuilt Presentation/AnalysisPresentation artifacts, including full/one-argument/bare Inner, full/partial Norm, Dist, canonical controls and typed fallback assertions. This is **implementer-run evidence plus independent source inspection**, not this reviewer’s fresh compilation. The owner also confirmed that the current ambient check permits a custom local dictionary on concrete Real. That remaining case and G-04 below keep the broader requirement open: equality to the current synthesized instance is not by itself evidence that a Real norm is the standard absolute-value function.

The user's host-owned navigation requirement is satisfied by the current API separation: `NavigationBindings` contains optional per-render `resolveLink`, `onActivate` and `onPreview`; `mountLeanPrint` forwards only that instance's bindings; typed targets contain semantic identity and context, not application URLs. Without bindings the output remains readable and inert. Static publication can opt into ordinary safe links without page JavaScript. The reviewer independently reran all **19 web unit tests**, the extracted **three-mount browser test**, and `experiments/runtime/static_link_probe.mjs`. All pass. The last probe disables page JavaScript and follows the equality operator link to its host-provided destination; it sees no nested anchors or KaTeX errors. Command-shaped parent fragments deliberately retain callbacks without a hyperlink when wrapping would alter TeX grouping; this limitation is now documented in `web/README.md`.

Optional adapters still depend on public Verso extensions, generic native nodes and `Verso.Output.TeX`; no upstream dispatcher replacement was found. The actual existing Verso dependency checkout's `git status --short` was empty during this read-only check. That establishes its current clean state, not a statement about unrelated repositories or all historical operations. Root core imports no Mathlib, Verso, ProofWidgets or browser runtime; optional package requirements remain explicit and pinned. The ProofWidgets presenter now consults typed `rendered.hasFallback`, avoiding its previous TeX marker-string inference.

The KaTeX generated-asset notice is now present: this reviewer compared the built runtime's leading banner against the exact installed package license, and it matches all 22 lines including the package/version header. Source inspection confirms the standalone HTML CLI embeds the same notice. An interim wheel regression was found when the new helper had `.mjs` extension but `pyproject.toml` packaged only `.ts` helpers. The owner renamed it to `web/katex-notice.ts` and changed both imports; the existing glob now includes it. This packaging repair is statically verified here; a fresh installed-wheel run was not performed during the active target build. Attribution documentation and NOTICE now describe redistributed KaTeX assets rather than only temporary feasibility output.

**G-04 [P1] OPEN STATIC FINDING — dictionary fidelity is still bypassed by inherited operator rules.** `vendor/LeanTeX/Builtins.lean:237–244` (`basicBinOpPrinter`) ignores parameter-kind evidence and every argument except the final two; `HAdd.hAdd`, `HMul.hMul`, order operators and other operations register this factory. The same file’s `Neg.neg`, `HDiv.hDiv`, `HPow.hPow` and membership handlers discard explicit dictionary positions. `packages/mathlib/LeanPrint/Mathematics.lean:455–460` also prints set inclusion for `LE.le` while ignoring the actual order instance. The current profile-only helper does not guard these dispatch paths. For example, two explicit `HAdd ℝ ℝ ℝ` dictionaries returning different constants reach the same two-operand `+` template by source inspection. This last example was not independently compiled during the no-build phase; the finding is grounded in the unconditional rule bodies, not presented as an executed regression. A reusable omission-compatibility check must protect inherited dispatch too, or unsupported explicit instances must preserve a generated-source alternative. The profile owner and coordinator were notified. G-01’s targeted Inner repair cannot close this broader fidelity requirement.

No new confirmed blocker was found in the host/per-instance binding or optional-adapter boundaries. G-01 and final target acceptance must use the pending compiled evidence; this follow-up does not claim their completion.

## Historical checkpoint evidence

The rest of this document records the earlier checkpoint, before structured printer and concrete live host integration. Its then-current open statements are superseded by the disposition table above.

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
