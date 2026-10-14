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

The current Python PDF renderer in AnalysisDefs has useful reusable typography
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
plan with TeX's page-aware typography. Reference clicks, editor positions,
and live diagnostics need an interactive host and optional reference metadata;
they are not required to render the semantic document. Source-version,
generation, selected declaration, cancellation and stale-result rejection
belong in a live transport envelope around plan requests/results, not in
the durable plan. LiveVerso already checks document version and selection
before publishing, aborts superseded renders, and guards RPC sessions;
those mechanisms can be moved behind a transport adapter. An offline plan
does not prove current editor state.

## Remaining implementation checks

The production emitters now consume the same schema-3 plan:
`python/leanprint/render_tex.py` exports `render_tex_with_trace`, and
`web/render.ts` exports `renderPlan`. Their CLIs emit independently observed
ordered traces. Both require `contractVersion: 1` and reject absent or
unsupported versions before projection. On the current
`experiments/core/sample-plan.json`, the traces match exactly (20 events)
and interactive KaTeX renders a fraction with a nested typed fallback as one
compositional formula. The current TeX also compiles with `pdflatex` to a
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

The full pinned corpus has not yet been exported to schema 3 or compared for
declaration/field/formula coverage. Visual PDF parity still needs rendered-page
inspection. A local, task-specific browser library path let Playwright launch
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
`scripts/browser_review.mjs` is ready to measure and capture 360px/1200px
screenshots of all eight target outputs; those outputs are not yet present in
`output/targets`, so full-corpus visual judgment remains open.

The opt-in browser mount uses the same HTML projection and KaTeX renderer
inside each panel. `npm ci --prefix web` followed by
`npm run --prefix web build:browser` succeeded when launched from `/tmp`,
producing an approximately 1.7 MB self-contained IIFE (generated output,
ignored by Git). On a fresh source-extracted held-out plan,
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
errors and the correct inner/outer target IDs. The full printer-integration
plan currently needs its compiler-owned `\LeanCode` HTML macro asset for
compositional fallback fragments; the renderer correctly rejects that missing
asset rather than inventing one. This establishes a working per-instance host
contract; it does not implement a graph or require an editor in the standalone
document.
