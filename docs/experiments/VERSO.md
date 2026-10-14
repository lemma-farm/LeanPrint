# Verso adapter feasibility and native probes

## Pins and isolation

The probes ran on 2026-10-14 with Lean `v4.35.0-rc2`, Verso
`9f8096e40b31715b1d8d5997f15a0bd832f7e37d`, and verso-slides
`5326d4f24c94604d8cd82257593aa51ccb0291f1`. The first two are the
installed toolchain and built Verso tree under
`/home/jaume/Projects/Research/ChatGPT/LiveVerso/backend`; the Slides driver
downloads only pinned source and assets into a `TemporaryDirectory`. It
compiles 18 Slides modules against the existing dependency oleans and removes
the downloaded tree afterward. No dependency tree, `.git`, or `.lake` build
output was copied, and the upstream checkouts were not edited. The optional
Lake package in `packages/verso` pins Verso and requires the root LeanPrint
package through `../..`. The separate `packages/slides` pins verso-slides and
requires `../verso`, so Manual and TeX consumers do not inherit Slides
dependencies. These experiments compiled with the existing backend
environment rather than running `lake update` or building shared dependencies.

The reproducible checks from the repository root are:

```sh
ESBUILD_MODULE=/home/jaume/Projects/Research/ChatGPT/LiveVerso/node_modules/esbuild/lib/main.js \
KATEX_MODULE=/home/jaume/Projects/Research/ChatGPT/LiveVerso/node_modules/katex/dist/katex.js \
KATEX_CSS=/home/jaume/Projects/Research/ChatGPT/LiveVerso/node_modules/katex/dist/katex.min.css \
  node scripts/build_browser_runtime.mjs
python3 experiments/verso/compile_native.py
python3 experiments/verso/compile_slides.py
LD_LIBRARY_PATH=/home/jaume/Projects/LeanPrint/.local/browser-libs/usr/lib/x86_64-linux-gnu:/home/jaume/Projects/LeanPrint/.local/browser-libs/lib/x86_64-linux-gnu \
  node experiments/verso/check_browser.cjs
LD_LIBRARY_PATH=/home/jaume/Projects/LeanPrint/.local/browser-libs/usr/lib/x86_64-linux-gnu:/home/jaume/Projects/LeanPrint/.local/browser-libs/lib/x86_64-linux-gnu \
  node experiments/verso/check_interactive.cjs
```

`compile_native.py` compiled Core Model/Plan, the missing Blog modules, and
the Generic/Html/Manual/Blog adapters into
`experiments/verso/output/lib/lean`, then ran `tests/NativeManual.lean`,
`tests/NativeBlog.lean`, and `tests/NativeLiterate.lean`. It also compiled the
read-only AnalysisDefs `tools/leanprint/Reference.lean` into the experiment
output and ran `tests/NativeBlueprintReference.lean`. It also ran
`tests/NativeInteractive.lean` when the opt-in browser bundle was present.
All five passed with the bundle built.
`compile_slides.py` compiled the pinned
Slides modules, the shared adapter modules, and ran `tests/NativeSlides.lean`;
it passed. The browser command uses Playwright installed in the existing
LiveVerso checkout and locally extracted browser libraries, then opens the
actual generated Manual and Slides pages. It found three KaTeX nodes in the
Manual formulas and two in Slides; both pages displayed `unknown_x` and
`unknown_rhs` as readable Lean fallbacks, with no visible `LeanCode` placeholder.
Screenshots are written under `experiments/verso/output/`.

The opt-in Manual browser probe opened the generated `interactive-test` page,
mounted the same complete planned lemma in two containers, and found both its
`Parameters` context and statement in each. A typed reference with ID `101`
received different host links (`#host-a-101` and `#host-b-101`); pointer preview
and click activation invoked only the corresponding host's callbacks. Each
callback received `Example.lemma` and the planned occurrence key. The page
retained its native static content for no-JavaScript rendering and emitted the
browser IIFE through Manual's asset mechanism. The browser check passed, and
the screenshot is `experiments/verso/output/interactive-browser.png`. A test
source span containing literal `</script>` survived the inert JSON embedding
and reached the host callback intact.

## Adapter entry points and observed behavior

| Adapter | Public entry point | Probe result |
| --- | --- | --- |
| Genre-independent | `Generic.formulaInline`, `formulaBlock`, `projectDocument`, `projectFlatDocument` | Built-in Verso math/code nodes typecheck for Manual and Blog Page/Post. The plan projection preserves core-chosen labels, scope continuation, numbered alternatives, and an equivalence arrow; it does no Lean-expression or notation inference. A `leanFallback` wins over even nonempty placeholder TeX. The explicit flat projection preserves interleaved section/content order when a native `Part` tree cannot. |
| Manual | `Manual.formulaBlock`, `formulaInline`, `embedDeclaration`, `projectDocument`, `projectFlatDocument` | A native external `block_extension` and `inline_extension` registered through Verso's API rendered actual single-page HTML and TeX via `manualMain`. The JSON payload round-tripped `Formula` provenance, exact literal source, structured reference fragments, and references. The CSS asset was emitted. TeX contains display/inline math and escaped `\LeanVerb` fallback, including a mixed TeX-left/Lean-right equation. Browser KaTeX activation passed. |
| Slides | `Slides.formulaBlock`, `formulaInline`, `config`, `projectDocument` | Pinned `VersoSlides.slidesMain` emitted HTML and CSS, and the browser rendered the math. The Slides extension type is closed, so this uses its public `ofHtml` constructor with escaped HTML and an embedded formula payload. Block formulas now use a block wrapper so successive formulas remain separate. No Slides TeX backend is exposed by this adapter. |
| Blog Page/Post | `Blog.formulaBlock`, `formulaInline`, `components`, `projectDocument` | Native `BlockComponent` and `InlineComponent` registration rendered both Page and Post through their real component methods. Page traversal collected the CSS asset. Blog's source has KaTeX selectors for `code.math.inline`/`.display` and its generated template includes KaTeX, but a complete Blog site build/browser run was not performed. |

The generic nodes are useful where a host renderer supports Verso's built-in
math and code nodes. The native adapters add host dispatch, serialized formula
metadata, and asset integration. In Manual, HTML callbacks and TeX callbacks
receive the original typed formula from extension `data`; in Slides and Blog,
the escaped `data-formula` HTML attribute or native component data carries it.
The original `PlannedDocument` also remains in `Generic.Projection.plan` so a
downstream host can retain source and identity information that Verso's
built-in math node does not encode. No genre dispatcher was copied or shadowed.

The public `Generic.embedDeclarationWith` and Manual/Slides/Blog
`embedDeclaration` functions return complete declaration blocks with a
`declarationId` and `occurrenceKey`. They include the planned context rows,
signature, statement or definition, and fields; the API does not call a
context-free preview a full lemma. A separate visual-paper plugin can place
these blocks inside its own layout and use the identity fields for its own
reading-panel context. No graph, publication, or destination model is part of
this package.

For interactive Manual, `Interactive.declaration` wraps the full static blocks
and an inert, HTML-safe schema-3 singleton plan in a container named by the
caller. `Interactive.withRuntimeAsset` registers the browser IIFE supplied by
the host only on opt-in pages. The host calls
`window.LeanPrintRuntime.mountLeanPrint(container, plan, bindings)` per
container; `resolveLink`, `onActivate`, and `onPreview` are host callbacks, so
the same lemma can appear twice with different link destinations and actions.
The static native Manual content remains available before mounting or without
JavaScript. Stock Verso KaTeX replaces each complete math node and does not
create per-term hit targets; the opt-in runtime uses typed fragments to create
those targets within each instance's shadow root. The adapter exposes
`data-math-fragments` and optional `data-math-context` metadata without
guessing navigation from visible TeX.

## Current limits and host inspection

The native `Part` projection rejects a parent that resumes ordinary content
after a child section, because Verso's `Part` stores content before subparts
and cannot retain that interleaving. The separate `projectFlatDocument` keeps
every block in order by rendering section headings as visible bold paragraphs;
that path loses native subpart navigation and numbering. Both paths flatten
inclusion wrappers in the rendered tree; their identity remains only in the
accompanying plan. They do not yet map planned section IDs/levels, `newPage`, links from
`MathFragment.reference`, or declaration navigation targets to native host
references. Alternatives and equivalence remain visibly distinguished, but
their layout has not been compared with current LeanPrint output. Exact source
is emitted only when a `SourceSpan` exists; the adapter does not invent source
from pretty printing. Neither the Manual nor Slides browser checks establish
full-output visual parity with the existing AnalysisDefs PDF or LiveVerso view.

AnalysisDefs' `tools/leanprint/Reference.lean` imports `VersoManual`. The
`NativeBlueprintReference` probe compiled that unmodified source and rendered
one actual `LeanPrint.Reference.document` together with the new native formula
extension via Verso's `extension_impls%`. Its HTML and TeX both contained the
reference entry and formula. This tests coexistence in the Blueprint-style
reference document path; it is not a rebuilt full AnalysisDefs Blueprint.
The `NativeLiterate` probe passed a synthetic module docstring through
`VersoLiterate.modToPage` with the Manual `LoadLiterate` instance, then rendered
the resulting part with the formula extension in HTML and TeX. It does not
test a real source module export or Blog's literate converter. LiveVerso's
`backend/LiveVerso/Exact.lean` obtains Manual extension implementations from
`extension_impls%`; importing the adapter should make its callbacks available,
but the live backend was not run end to end. Blog's literate converter and
unknown genres still need their own rendering and asset checks; generic
typechecking alone is insufficient.

The generated Manual TeX uses Verso's normal document TeX pipeline and native
extension `toTeX` callbacks for mathematical leaves. The formula callback is
public as `Manual.formulaTeX`, and it uses `Generic.formulaView` to choose math
versus Lean fallback. It has not yet handled document-level TeX preamble
assets/macros or established PDF layout parity.
