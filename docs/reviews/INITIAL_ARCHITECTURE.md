# Initial independent architecture review

Review date: 14 October 2026. Reviewer: independent Astra agent `/root/feedback/architecture_audit`, with additional packaging/consumer review by `/root/feedback`. The Astra reviewer inspected the worktree based on commit `1a0036a` while implementation was being added concurrently. It applied the read-only library-review workflow; neither reviewer ran Lean/Lake builds or changed implementation files. This is evidence of a static review, not a completed runtime verification.

The findings were initially open. The follow-up [independent reverification](ARCHITECTURE_RECHECK.md) records their latest dispositions, executed checks and remaining limits. Initial evidence is intentionally retained even when line numbers move or implementation changes. Implementer reports alone do not close findings.

Paths are relative to the repository root. Line references identify the initial inspected versions; named functions and quoted expressions provide stable anchors through concurrent edits. The review standard is [FEEDBACK.md](../FEEDBACK.md), especially mathematical fidelity, scoped identity, authored source provenance and common PDF/live semantics. P1 denotes a correctness or usable-output blocker; P2 denotes a material contract, integration or usability defect.

## Findings

### IA-01 [P1] Mathematical instances disappear from formulas and evidence

**Latest status:** STATIC REPAIR — final mathematical-printer regression unverified. See the [recheck](ARCHITECTURE_RECHECK.md); the evidence below is the original finding.

**Initial evidence:** `packages/mathlib/LeanPrint/Mathematics.lean:613–630` filters application arguments through `explicitArgs`, then renders `Norm.norm` using only its operand and carrier. `LeanPrint/Export.lean:182` excludes instance arguments from full expression export.

**Failure:** `@Norm.norm α n₁ x` and `@Norm.norm α n₂ x` both become `‖x‖`; an arbitrary norm on `ℝ` can become `|x|`. These expressions need not mean the same function. Removing the instance from full evidence prevents a downstream audit from recovering the distinction. SpaceHierarchy compatibility checks elsewhere do not protect the norm rule.

**Required correction:** Preserve the actual instance dependency. Use conventional notation only when canonical compatibility is established; otherwise distinguish the instance without silently inventing a standard norm.

**Verification:** Render two different norms on one carrier, including a noncanonical real norm, through full and compact exports and both consumers. Assert distinct mathematical output/evidence and canonical output for the ordinary instance. Covers FB-03 and FB-12.

### IA-02 [P1] Explicit real annotations remain visually erased

**Latest status:** STATIC REPAIR — compiler-to-consumer annotation/coercion verification pending. See the [recheck](ARCHITECTURE_RECHECK.md); the evidence below is the original finding.

**Initial evidence:** `packages/mathlib/LeanPrint/Mathematics.lean:1316–1326` deliberately removes the visible effect of `LeanPrint.explicitType` when the type reduces to `Real`. `tests/corpus/analysisdefs/tests/ExplicitTypes.lean:14–18` blesses that older behavior; its later `typedTex` assertion only checks hidden metadata.

**Failure:** Explicit `(0 : ℝ)` and inferred `0` display identically, contrary to the user's final explicit-annotations-only correction. Metadata capture in `Source.lean` does not satisfy a visible presentation requirement.

**Required correction:** Preserve an authored annotation's visible distinction while leaving inferred values unmarked. Retain the legacy test as historical evidence, but do not treat its old expectation as the new specification.

**Verification:** Independent expected output for explicit `(0 : ℝ)`, inferred real zero and an explicit coercion; check ordinary formulas and restricted-binder compaction in both consumers. Covers FB-06.

### IA-03 [P1] Compact export loses binder identity before reference collection

**Latest status:** PARTIALLY VERIFIED — isolated full/compact bridge reference probe passes; actual extraction pending. See the [recheck](ARCHITECTURE_RECHECK.md); the evidence below is the original finding.

**Initial evidence:** `LeanPrint/Export.lean:174–176` replaces ordinary application arguments with `[]` in compact mode. `LeanPrint/Bridge/LegacyDocument.lean:26–52`, `referencedIds`/`formulaData`, subsequently discovers references only by traversing the reduced JSON.

**Failure:** The compact formula for `P x` loses `x` even though the full formula retains it. The live path therefore weakens scope validation and identity-aware navigation.

**Required correction:** Collect identity references directly from the original expression before compaction, and represent any incomplete reference evidence honestly.

**Verification:** Full/compact export of `∀ x, P x`, nested applications and shadowed binders must expose the same dependency identities. A deliberately unbound reference must still fail validation. Covers FB-03, FB-07 and FB-13.

### IA-04 [P1] Lets, destructuring and predicate scopes omit introduced IDs

**Latest status:** STATIC REPAIR — actual exporter-to-validator scope cases unverified. See the [recheck](ARCHITECTURE_RECHECK.md); the evidence below is the original finding.

**Initial evidence:** `LeanPrint/Export.lean:164–166` and `210–212` omit fresh IDs from destructured/let bindings. Predicate scopes at `Export.lean:146–149` also introduce a local without exporting its ID. `LeanPrint/Bridge/Legacy.lean:111–119` rejects an ordinary binding without an ID.

**Failure:** A definition containing `let y := x + 1; y` fails schema-2 ingestion, or a placeholder scope has no original binder even though the body refers to it. Inventing an unrelated display name cannot repair that semantic identity.

**Required correction:** Export every actual fresh binder identity and preserve it through typed ingestion, including grouped source binders.

**Verification:** Actual exporter → bridge → validator cases for dependent lets, nested product destructuring and predicate scopes, with identity equality between introductions and uses. Covers FB-08 and FB-09.

### IA-05 [P1] Record field scope is not represented as a dependent telescope

**Latest status:** PARTIALLY VERIFIED — isolated core dependent-record tests pass; extraction/inheritance pending. See the [recheck](ARCHITECTURE_RECHECK.md); the evidence below is the original finding.

**Initial evidence:** `LeanPrint/Core/Validate.lean:57–65` originally validates all fields against declaration parameters only. `Core/Model.lean:75–90` lacks a semantic field binder distinct from projection identity. `Bridge/Legacy.lean:176–179` derives field IDs from declaration names.

**Failure:** Faithful `{ n : Nat; v : Fin n }` evidence is rejected when the type of `v` references `n`. Deleting that reference to satisfy validation would hide the problem. Inherited dependent fields require the same ordered scope.

**Required correction:** Model and validate record fields in dependent telescope order, retaining actual binder identities and original field coverage. Grouped views must use that same scope.

**Verification:** Positive dependent-field and inherited-dependent-component cases; reversed-order and wrong-ID negative cases. Test the actual record exporter, not only hand-constructed core values. Covers FB-03 and FB-08.

### IA-06 [P1] Planning drops proof/instance lets still used downstream

**Latest status:** REPAIRED AND VERIFIED — core used-proof-let regression passes. See the [recheck](ARCHITECTURE_RECHECK.md); the evidence below is the original finding.

**Initial evidence:** `LeanPrint/Core/Plan.lean:58–64`, the `.letBindings` branch, filters all bindings whose kind is not `.variable`.

**Failure:** A valid tree introducing `h : P := proof` whose later formula references `h` becomes a plan displaying an unbound `h`. Validating only the original tree does not catch the planner's loss.

**Required correction:** Suppress a binding only when absent from all subsequent presentation dependencies, or perform a justified, recorded substitution.

**Verification:** Preserve used proof/instance lets, including uses in later binding types and values; permit unused hidden proof terms where appropriate. Check scope preservation after planning. Covers FB-09.

### IA-07 [P1] HTML macro assets disappear at the schema boundary

**Latest status:** PARTIALLY VERIFIED — scoped consumer macros pass; extraction-to-both-consumers pending. See the [recheck](ARCHITECTURE_RECHECK.md); the evidence below is the original finding.

**Initial evidence:** `LeanPrint/Export.lean:534–536` emits declaration `htmlMacros`. `LeanPrint/Bridge/Legacy.lean:263–275` originally copies only `texPreamble`/`glyphs`, leaving `Core.Assets.htmlMacros` at `{}`.

**Failure:** A `print_html_macro` symbol with a TeX preamble definition works in PDF but is undefined in HTML. A naive document-wide macro merge would introduce another bug when declarations capture different definitions.

**Required correction:** Transfer macro assets with captured declaration scope and a defined conflict policy. Preserve scope during formula rendering; macro expansion mutations must not leak between formulas/declarations.

**Verification:** Custom macros through actual independently rendered PDF/HTML entry points, including two declarations that intentionally use the same macro name differently. Covers FB-05 and FB-13.

### IA-08 [P2] Declaration capture omits parts of the presentation environment

**Latest status:** STATIC REPAIR — upstream dispatcher capture/restoration wired; execution pending. See the [recheck](ARCHITECTURE_RECHECK.md); the evidence below is the original finding.

**Initial evidence:** `LeanPrint/Export.lean:540–547`, `592–594` and `631–635` capture/restore notation rules, scoped overrides and field names. `LeanPrint/Registry.lean:183–188` still consults global `tex_name`, `tex_notation` and `views` in the final environment.

**Failure:** Adding `attribute [tex_name "F"] f` after selecting a theorem mentioning `f` restyles that earlier theorem during export.

**Required correction:** Capture an immutable presentation context containing every registry that influences interpretation. Do not solve this by copying backend-specific caches.

**Verification:** Select a declaration, add a global annotation or expansion registration, select another declaration, then export both after scope closure; the first must retain its original presentation. Covers FB-05.

### IA-09 [P2] Imported inclusion loses original source provenance

**Latest status:** STATIC REPAIR — persistent ownership implemented; two-module exact-source test pending. See the [recheck](ARCHITECTURE_RECHECK.md); the evidence below is the original finding.

**Initial evidence:** `LeanPrint/Source.lean:37–42` discards imported `sourceEntries` with `addImportedFn := fun _ => #[]`. `LeanPrint/Export.lean:637–641` looks only in that collection when attaching source spans.

**Failure:** `#render Imported.definition` cannot retain its original exact source span even when the defining module captured one.

**Required correction:** Separate persistent source ownership from the current document's selection list. Imported source ownership must not cause every imported declaration to appear in a reference document.

**Verification:** Two-module fixture: the second includes a declaration from the first and retains the first's exact bytes/file/range, without listing unrelated imported entries. Covers FB-04 and FB-15.

### IA-10 [P2] Formula contract cannot support precise atom hover

**Latest status:** OPEN END-TO-END — fragment plumbing exists; extracted local targets and Lean host absent. See the [recheck](ARCHITECTURE_RECHECK.md); the evidence below is the original finding.

**Initial evidence:** `LeanPrint/Core/Model.lean:28–35` represents a formula using flat TeX and binder references without occurrence locations or constant targets. `packages/verso/LeanPrintVerso/Generic.lean:13–14` projects it to a plain TeX math node.

**Failure:** For `f x + g x`, consumers cannot associate each rendered atom with its target without reconstructing semantics or parsing typography. Binder references alone do not identify repeated occurrences or constants.

**Required correction:** Add semantic occurrence/fragment mapping and preserve it through relevant interactive adapters. A generic native math projection may intentionally lose interaction, but that limitation must be explicit rather than counted as hover support.

**Verification:** Hover/click the two distinct constants and repeated variable occurrences in a real browser; confirm correct source targets and limited highlight regions. Covers FB-07 and FB-15.

## Additional CLI and consumer findings

### IA-11 [P1] Installed Python package cannot provide advertised HTML CLI

**Latest status:** REPAIRED AND VERIFIED (interim Python distribution only) — installed wheel renders all formats with documented external KaTeX. See the [recheck](ARCHITECTURE_RECHECK.md); the evidence below is the original finding.

**Initial evidence:** `python/leanprint/__main__.py:52–60` locates `web/render-cli.ts` relative to the source checkout using `Path(__file__).resolve().parents[2]`. `pyproject.toml:15–19` packages only the Python namespace and `*.css`. The initial `tests/test_acceptance.py:308–315` CLI check injects checkout `PYTHONPATH`, so it cannot establish installed-package behavior. The function remains named `check_cli_contract` as lines move.

**Failure:** A wheel installation lacks the repository-relative TypeScript executable and therefore cannot run advertised `--format html`. Merely adding the script to the source checkout does not repair the wheel.

**Required correction:** Package executable HTML assets and document their runtime/dependency contract, or explicitly limit the distribution to a source-checkout workflow without advertising portable installed HTML support.

**Verification:** Build/install the package into an isolated temporary environment, change outside the checkout, and invoke all advertised formats with no injected checkout paths. Confirm missing optional runtime dependencies produce actionable diagnostics. Clean temporary environments afterward.

### IA-12 [P1] Literal fallback is rejected unless mathematical TeX is supplied

**Latest status:** REPAIRED AND VERIFIED (Python/TypeScript consumers) — empty-TeX escaped fallback succeeds. See the [recheck](ARCHITECTURE_RECHECK.md); the evidence below is the original finding.

**Initial evidence:** In the initial `python/leanprint/render_tex.py:43–58`, `_inline`/`_display` call `_formula` before testing `leanFallback`; `_formula` at lines 24–34 rejects empty TeX. Initial `web/render.ts:32–39` similarly validates TeX before fallback handling. The independent CLI fixture supplies `{ "tex": "", "leanFallback": "<img src=x onerror=alert(1)> & Ω" }`.

**Failure:** A valid literal Lean fallback has no mathematical rendering yet is rejected, defeating the unsupported-vocabulary path. Forcing arbitrary fake TeX into the model is not a meaningful correction.

**Required correction:** Treat explicit fallback content as an independent presentation alternative, escaping it correctly. Keep generated fallback distinct from exact authored source.

**Verification:** Both consumers and installed CLI render empty-TeX fallback without executing HTML, losing Unicode, or silently treating it as mathematics. Test malicious markup-like text, backslashes and multiline source. Covers FB-04.

### IA-13 [P2] Consumer ignores short-quantifier planning hints

**Latest status:** REPAIRED AND VERIFIED — real narrow/wide targeted quantifier geometry passes. See the [recheck](ARCHITECTURE_RECHECK.md); the evidence below is the original finding.

**Initial evidence:** Initial `web/render.ts:50–58`, the `scope` branch, always emits separate block body elements. Initial `BASE_CSS` at line 131 has no measurement/compaction mechanism. Planned `compactBody` and `joinNextScope` are not consumed there.

**Failure:** Short quantifier chains always break into separate lines despite repeated user requests to inline when measured to fit. This is a concrete layout regression, not an abstract demand for arbitrary aesthetic improvement.

**Required correction:** Consume structural compaction hints through actual available-width measurement or a justified layout mechanism; preserve scope semantics at every width.

**Verification:** Wide and narrow real-browser captures of a short alternating quantifier chain and a long one, with no clipping or scope ambiguity. Covers FB-09 and FB-11.

### IA-14 [P2] Mathematical docstring markup differs across consumers

**Latest status:** REPAIRED AND VERIFIED — paired prose/escaped-delimiter regressions pass. See the [recheck](ARCHITECTURE_RECHECK.md); the evidence below is the original finding.

**Initial evidence:** Initial `python/leanprint/render_tex.py:63–75`, `_prose`, recognizes explicitly delimited mathematics and backticks. Initial `web/render.ts:74–78`, `field`, uses `escapeHtml(value.doc)` directly; declaration prose follows the same plain-text pattern.

**Failure:** A docstring containing `$x^2$` or inline source code is formatted as intended in PDF and remains literal markup in HTML. This contradicts shared exposition behavior even when theorem formulas agree.

**Required correction:** Establish the supported prose markup contract and implement equivalent behavior in both consumers. Prose formatting must not become a source of inferred formal conditions.

**Verification:** Identical paragraph, field and declaration prose with math/backticks, escaped dollar signs and ordinary markup-like text, checked through both rendered outputs. Covers FB-11 and FB-13.

## Interpretation and follow-up

The independent review found useful package separation and an appropriate public Verso extension approach. Neither establishes fidelity by itself: a typed wrapper cannot restore information erased before ingestion. Several files were still scaffolding, so absence of a feature is not represented as a claim that a completed release regressed. Nevertheless the concrete losses and unusable paths above must be repaired or explicitly remain unmet acceptance requirements.

Owner notifications were sent during review. The compiler owner acknowledged work on instance fidelity, explicit annotation display, compact references and binder IDs. The core owner reported dependent record IDs/telescope validation, used proof-let retention and declaration-local macros. Consumer fixes were being added after feedback. These were implementation reports at initial review time. The later independent checks and current dispositions are recorded separately in [ARCHITECTURE_RECHECK.md](ARCHITECTURE_RECHECK.md).
