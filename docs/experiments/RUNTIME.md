# Portable rendering and live runtime experiment

## Executed probe

`python3 experiments/runtime/test_probe.py` reads the existing AnalysisDefs
`coarse-de-giorgi.json` export without changing it. It selects the real
`AnalysisDefs.Analysis.HasWeakDerivativeArrayOn` declaration, copies its
exported logical tree and explicit presentation assets into one probe JSON,
and gives that same JSON to independent Python/TeX and Node/KaTeX emitters.
The test runs `pdflatex` and KaTeX using LiveVerso's installed `node_modules`
through `NODE_PATH`; it creates and cleans one temporary output directory.

The probe passed on 2026-10-14: 106,510-byte PDF, 1,477,768-byte standalone HTML,
six successfully rendered KaTeX formulas. Independent checks assert the three
top-level conjuncts, the nested binder identity `_uniq.7426`, and five total
branch items in each output. The HTML embeds the installed KaTeX CSS and font
bytes as data URIs; no
dependency tree is copied. This verifies that backend renderers can preserve
the exported group/scope order while consuming exact printed formulas. It
does **not** establish pixel parity or complete coverage of the 51-declaration
PDF corpus; its TeX styling is intentionally minimal.

## Contract implications

The durable mathematical plan includes declaration identity from the
qualified Lean name, binder identity from elaboration, formula TeX, literal
source and provenance where available, and an explicit logical node union:
formula, scope, assumption, group, and let. A scope carries its already chosen
label, ordered bindings, continuation, and child. An assumption carries its
ordered planned premises separately from proof-binder evidence; renderers
never print the raw premise summary a second time. A group carries role and
ordered children. The Lean planner must decide guards, bounded
quantifiers, grouping and labels once. A backend should never inspect
`fn.name`, reconstruct implication/binder structure, or hash displayed text
for identity. The existing `_uniq.*` binder IDs are useful within one export,
but their stability across re-elaboration has not been established; a stable
public binder key needs a source or elaboration identity contract.

Presentation assets must travel explicitly: TeX packages/preamble, HTML
KaTeX macros, and glyph mapping. In the legacy corpus, TeX packages are
document-level, while LiveVerso's `htmlMacros` are declaration-level; the
schema-3 plan should preserve both scopes. Treat each KaTeX macro map as
immutable per declaration because KaTeX may mutate its `macros` option.
Reject malformed formula artifacts. A mathematically unsupported printer rule
must carry an explicit generated or literal Lean fallback and diagnostic;
neither renderer should invent a mathematical replacement.
Escaping of prose, literal source, HTML attributes, and TeX text must remain
separate from mathematical TeX leaves.

The archived Python PDF renderer in AnalysisDefs has useful reusable typography
and page-break techniques (`PrintScope`, condition lists, inherited-field
blocks, measured compact rows, continuation headings). Its schema-2
`logical_tree` compatibility path still groups legacy expression trees; that
logic belongs in an import migration, not a new PDF backend. LiveVerso's
`leanprintLayout.ts` already prefers exported `logical` trees but its archived
schema-2 fallback infers bounded membership, restrictions, and typed bounds.
Its HTML structure/CSS classes, source fallback, and declaration-scoped macro
handling can migrate; the inference fallback must stay outside the canonical
renderer. TeX's measured width and page breaks can differ from browser
layout without changing semantic grouping. For a planned compact direct
conclusion, the interim TeX oracle measures the whole inline box in the
current TeX context. It prints inline only when width is below
`\linewidth` and height plus depth is at most `2\baselineskip`; otherwise it
uses the full scoped fallback. The three ported implication tests exercise
normal, wide, tall, and 1cm-indented cases with `pdflatex` and pass. This
physical geometry rule must also hold in the native Lean/Verso TeX emitter.

## Capability boundary

Static HTML can contain all canonical declarations, headings, source text,
and pre-rendered KaTeX with bundled local CSS/fonts. PDF can print the same
plan with TeX's page-aware typography. The browser mount can bind typed term
targets to per-instance host callbacks or ordinary static `href`s when a host
supplies destinations. The current native Generic/TeX/PDF projection retains
the same formula content but does not emit term-level hyperlinks or invoke a
term resolver; the Verso Manual opt-in panel gets that behavior by mounting
the browser renderer. Editor positions and live diagnostics likewise need an
interactive host; none is required to render the semantic document. Source-version,
generation, selected declaration, cancellation and stale-result rejection
belong in a live transport envelope around plan requests/results, not in
the durable plan. LiveVerso already checks document version and selection
before publishing, aborts superseded renders, and guards RPC sessions;
those mechanisms can be moved behind a transport adapter. An offline plan
does not prove current editor state.

## Projection checkpoint and earlier checks

This section records the version-2 checkpoint. Current producers emit version 3
with explicit editorial selections, and readers accept versions 1–3. See the
[PDF presentation review](../reviews/PDF_PRESENTATION.md) for the subsequent
contract, traces and validation; the historical measurements below are retained.

The production document path projects the same schema-3 plan through native
Lean/Verso TeX/PDF (`LeanPrintVerso.RenderTeX`) and browser HTML/KaTeX
(`web/render.ts`). `python/leanprint/render_tex.py` remains an independent
TeX oracle for comparison and migration tests, not the production PDF emitter.
The native and browser CLIs emit independently observed ordered traces.
Receivers require `contractVersion: 1` or `2` and reject absent or unsupported
versions before projection. The current canonical contract is
version 2: its ordered block tree is the only serialized declaration source;
both receivers index the original block values by reference. The browser and
Node compiler boundary share a dependency-free `web/plan.ts` indexer, so
accepting a plan does not load KaTeX or clone the mathematics. The explicit
version-1 compatibility reader checks that every redundant flat declaration
matches the corresponding block value, ignoring JSON object-key order, and
rejects contradictory indices. On the current
`experiments/core/sample-plan.json`, the traces match exactly (20 events)
and interactive KaTeX renders a fraction with a nested typed fallback as one
compositional formula. The Python TeX oracle also compiles with `pdflatex` to a
99,345-byte PDF. `tests/test_render.py` checks a separate fully specified
theorem/definition/record/literal plan, including inherited fields,
source fallback, theorem context rows, macro assets, TeX compilation and trace
equality. Its Core-sample test checks assumption premise order and the nested
fraction fallback against the independently emitted HTML trace.
`web/test_render.ts` checks declaration macro scoping, escaped prose delimiters,
typed navigation identity, occurrence keys, and explicit mixed-equation
fallback. `web/live.ts` gates an unsaved source snapshot with monotone
version, generation, cancellation, selection and dependency fingerprint;
its race tests pass.

The first probe preceded the full pinned target pipeline. The later acceptance
run exports all eight target families to schema 3, compares declaration,
field, formula and hierarchy traces, and writes the resulting plans and HTML
under `output/targets`. Native PDF review rasterizes every page. A local,
task-specific browser library path let Playwright launch
without modifying the system. `experiments/runtime/browser_probe.cjs` then
opened an earlier Core sample HTML at 360px and 1200px: three nested reference
markers (102, 120, 121), zero KaTeX errors, and no document horizontal overflow
at either width. The two identical printed `x` references produced distinct
hover and click callbacks for IDs 120 and 121. This is a functional navigation
probe over manually specified Core reference fragments, not proof that fresh
Lean extraction assigns distinct IDs or resolves source targets, nor a
pixel-parity claim for the larger corpus.

`experiments/runtime/joined_scope_probe.mjs` measures a short planned
“There exists … For every …” scope chain in Chromium. At 1200px both binder
headers and the conclusion share y=205; at 360px they wrap to y=205/233/260.
Neither view has a KaTeX error or document horizontal overflow. This tests
the layout behavior itself, not only the `compact-body`/`joined-scope` classes.
`scripts/browser_review.mjs` measures and captures 360px/1200px screenshots
of all eight target families and the two examples. Its first full run exposed document-level
horizontal overflow despite zero KaTeX errors; that checkpoint is preserved
in `output/acceptance/browser/report-first-overflow.json`. A generic CSS
containment change passed injected Chromium checks at both widths. After
regeneration with the final planner output, the hash-pinned
`output/acceptance/browser/report.json` records 20 inspected views of all ten
outputs: exact viewport document widths, matching declaration counts, zero
KaTeX errors and no browser page errors. Top, final-declaration and applicable
scope screenshots were inspected at both widths; the two Navier `ι` fallback
regions and both Coarse weighted set-builder declarations have additional
inspected screenshots. Long mathematics scrolls within its row; the real
keyboard-focus probe in `output/acceptance/browser/scroll-access.json`
confirmed ArrowRight exposes hidden portions without widening the document.

The opt-in browser mount uses the same HTML projection and KaTeX renderer
inside each panel. `npm ci --prefix /home/jaume/Projects/LeanPrint/web`
followed by `npm run --prefix /home/jaume/Projects/LeanPrint/web build:browser`
succeeded when launched from `/tmp`,
producing an approximately 1.7 MB self-contained IIFE (generated output,
ignored by Git). The builder now preserves the installed KaTeX `LICENSE` text as the IIFE's
opening JS banner, so native adapters that copy the complete bundle also
carry its notice. The standalone HTML CLI embeds the same notice after its
doctype alongside its embedded KaTeX CSS and fonts.
On a fresh source-extracted held-out plan,
`experiments/runtime/host_mount_probe.mjs` mounted three panels
at once. Two host bindings resolved the same compiler-extracted binder to
different `href`s and received their own preview/activation callbacks; the
third had no destination or callbacks. All three rendered five declarations
without KaTeX errors. The test verified shared styles, default omission of
the redundant document H1, and that an obsolete dispose handle cannot remove
a newer mount. The native Verso Manual opt-in two-panel browser probe also
passed with full context rows, separate host actions, and preserved static
fallback. Callback-only targets respond to Enter and Space, while linked
targets retain native anchor keyboard behavior; the browser probe checks both
and verifies focus attributes are restored on disposal. A separate browser
probe on the actual `PrinterIntegration.literalBoundary` extraction observed a
non-navigable group boundary and nested constant references, with zero KaTeX
errors and the correct inner/outer target IDs. The full 14-declaration
printer-integration plan also renders without KaTeX errors after the compiler
registered `\LeanCode` as a declaration-scoped asset: its grouped fallback
stays one math expression with three stop boundaries. The same probe clicks
two visually identical `x` constants extracted from Lean and receives
different `PrinterIntegration.leftX` and `PrinterIntegration.rightX` targets.
It also clicks the shadowed local binders and receives separate `_uniq.2263`
and `_uniq.2264` identities in the latest extracted plan.
`experiments/runtime/static_link_probe.mjs` renders the same typed-link
mechanism to standalone KaTeX HTML, disables page JavaScript in Chromium,
then follows the second `x` occurrence's ordinary anchor to a locally
fulfilled URL. Both same-ID `x` occurrences retain separate typed destinations
and the parent `=` retains its own link, with no nested anchors.
`experiments/runtime/repeated_occurrence_probe.mjs` mounts a v2 plan in two
independent browser hosts: the same semantic ID twice in one formula has
separate structural marker ordinals, typed occurrences, links, preview and
activation callbacks. A default host invents no destination.
`experiments/runtime/extracted_occurrence_probe.mjs` repeats that check on
the fresh Lean-extracted `PrinterIntegration.repeated` plan: the two visible
`x` references share binder ID `_uniq.2241` but have typed occurrences 5 and
6. Chromium routed each marker to its own URL and callback in two independent
hosts; the default host had no URL, and all three had zero KaTeX errors.
TeX command fragments that cannot be independently
wrapped stay callback-only in interactive mounts; `web/README.md` records
that bounded hyperlink limitation.
In the Navier plan, two explicit generated-Lean fallback fragments contain
`\\char953{}` for the binder `ι`. Installed KaTeX reports one text-mode font
metrics warning per fragment, but isolated Chromium rendered the glyph with
zero KaTeX errors. It uses a fallback font rather than matching the surrounding
monospaced code exactly; the final narrow/wide review captures both regions
to check for overlap. No glyph-specific mathematics substitution is applied.
This establishes a working per-instance host contract; it does not implement
a graph or require an editor in the standalone document.

The actual live compiler/client integration produced an accepted unsaved
schema-3 plan at `output/acceptance/live-plan.json` for source hash
`45b3f33973c54e1fc2e1aa4b0ae009f2cfb1584886ced53e5b2c4a9412956858`
and dependency fingerprint
`6dd9413a8d29b6973b079b6e13495b29db4bb1f882876296ae341dd5a0029d89`.
`experiments/runtime/live_projection_probe.mjs` mounted it in Chromium,
verified visible `u+0=u`, dispatched the extracted `_uniq.107` binder target
with its declaration context, and observed zero KaTeX errors or nested links.
This is an unsaved-buffer compiler/client/browser chain; a production editor
host and source-range-to-editor-URI navigation remain separate integration
work.

The bounded host-composition probe `experiments/runtime/live_host_probe.mjs`
passed again against the final built Lean compiler. It uses actual
unsaved stdin snapshots through `createLeanCompiler` and `LivePlanClient`,
while host-supplied prose updates independently. On an edit with a deliberate
`#eval IO.sleep 1200`, new prose was assigned synchronously in 0.2 ms. At
the first browser frame (14.5 ms), the prior mathematical view was still
visible and explicitly marked stale for version 2. The newly compiled math
became current at 2380.2 ms browser time (2398.61 ms wall); the on-disk source
was unchanged, and Chromium reported zero KaTeX or page errors. The report
`output/acceptance/browser/live-host.json` pins both source snapshots,
dependency fingerprint and browser bundle hashes. This demonstrates host
composition with real Lean latency, not a Verso prose parser or full editor.

## Browser timing evidence

`scripts/browser_performance.mjs` records SHA-256 hashes of the plan, browser
bundle, source wrapper, and frozen Navier source snapshot. Each case has three
fresh Chromium contexts and five remounts in one reused context after a warmup.
Plans are streamed over a task-local HTTP server and parsed inside Chromium,
so a large plan object never crosses Playwright's control channel. The report
separates browser fetch/parse, bundle-load wall time, synchronous
KaTeX/render/DOM mount, time through font readiness and two animation frames,
and CDP-inclusive wall time. It checkpoints each attempt, including failures.
Fresh contexts reuse one browser process and possibly warm OS caches; none of
these numbers include Lean compilation, live transport, or editor startup.

An interim run on the then-current five-declaration Core sample and actual
14-declaration printer-integration plan passed all 16 measured mounts. The
printer plan in that report had a 1,277,222-byte input and median mount/visible times of
61.2/141.7 ms in fresh contexts and 20.0/53.0 ms in the reused context in
the latest run. These are observed values under current machine load, not a
latency guarantee. The
machine-readable run, individual values and hashes are at
`output/acceptance/browser/performance-printer.json`. That historical report
predates the final Navier contract; no Navier timing claim follows from it.

An earlier source-extracted schema-3 v2 printer Integration plan was measured
after the compact contract. Its 391,088-byte plan
has SHA-256 `c1cbb4aa8c3cd2d203c5084507ea945a3bbc03181ade744a4eababdffb4e24d1`;
the 2,254-byte `tests/printer_structure/Integration.lean` source has SHA-256
`2bb2b94bc68a84213bb1421a76a146d6d5d7ad54a3cbaf73b210baecd18d77db`.
All three fresh Chromium contexts, the warmup and five reused-context mounts
passed with 14 declarations and zero KaTeX errors. Fresh medians were 19.8 ms
browser fetch/parse, 66.8 ms mount, 86.5 ms through fonts and two frames,
and 301.23 ms bundle-injection-to-visible wall. Reused-context medians were
25.3 ms mount and 33.7 ms visible. Individual values, environment and bundle
hashes are in `output/acceptance/browser/performance-small.json`. This is a
browser projection measurement, not unsaved Lean compilation.

An additional full-document run used the source-extracted 31-declaration
CKN reference plan (`output/targets/ckn-reference/plan.json`, SHA-256
`4e749601eaaa45b120335587b2964a4dd804cf7f81f394957ad367ebeb2a8843`)
and its 14,403-byte Lean source (SHA-256
`7304e00dde52607b7566d9500237c29f584efb8042b45be0c543590f40736825`).
All three fresh-context and five reused-context mounts passed. Median
mount/visible times were 43.7/82.3 ms fresh and 26.9/49.9 ms reused. The
individual runs and environment hashes are in
`output/acceptance/browser/performance-ckn-reference.json`; this CKN run is
additional historical evidence.

The final `output/acceptance/browser/performance.json` pins the current
browser bundle and both canonical plans. The small, source-extracted
Integration plan is 390,504 bytes (SHA-256
`f43c1de7cc6ebd774e3d7849d8d25fa2b66bcac909ad9a826e4ee93d909afbbe`);
the Navier plan is 293,525,376 bytes (SHA-256
`b29e9444a48e1b8957facd28c2c66d0c24b7916ae4c056fc360b2da941b07c11`)
with 873 declarations. For each plan, three fresh Chromium contexts and five
reused-context mounts passed with zero KaTeX or page errors. The small plan's
fresh bundle-injection-to-visible median was 219.09 ms, with a 31.4 ms
reused-context visible median. Navier's corresponding medians were
11,245.76 ms and 7,871.5 ms. Navier browser fetch/parse alone had a
3,009.5 ms fresh-context median and synchronous mount had a 3,779.5 ms
median. Fresh context here means a new context and page in one already
running Chromium process; file and OS caches may be warm. These values show
the real cost of mounting the complete large plan and do not imply an editor
latency guarantee.

`scripts/navier_end_to_visible.mjs` adds one actual warm-dependency
source-to-visible observation in
`output/acceptance/browser/navier-end-to-visible.json`. It rewrote only the
output destination in the 333-byte frozen Navier export wrapper, imported the
already compiled 1,693,008-byte expanded owner, ran Lean export and canonical
conversion in separate processes, streamed the resulting plan to Chromium,
and waited for fonts plus two animation frames. The generated plan's SHA-256
matched the final target exactly. Total wall time from source export start to
visible frame was 126,160.76 ms: 106,289.88 ms source export, 9,816.18 ms
conversion/planning, and 9,792.79 ms browser fetch/parse/mount/visible;
browser launch and bundle load account for part of the remaining interval.
This one observation does not include a cold dependency build or
re-elaboration of the expanded owner, and it is not an incremental-editor
measurement. The 293.5 MB plan and multi-second browser projection are a
substantial scalability cost for whole-corpus rendering; hosts can select
smaller plan subsets when their interaction calls for them.
