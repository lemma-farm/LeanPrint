# Shared browser rendering package

`@leanprint/render` is a private, independently consumable browser package.
After `npm run --prefix web build`, its main ESM entry exposes the pure
renderer and strict decoder; `@leanprint/render/mount` exposes browser mounting
with KaTeX, and `@leanprint/render/navigation` exposes delegated reference actions.
The existing IIFE remains available for Verso assets. No entry requires
LiveVerso, the visual-paper plugin, or their application frameworks.
`build:types` emits standalone `.d.ts` declarations using the pinned build-only
TypeScript compiler; consuming the package does not require TypeScript at runtime
or `allowImportingTsExtensions`. `build:browser` alone remains sufficient when
embedding only the IIFE as a Verso asset.

New editor and reader integrations should use `mountDeclaration(container,
{occurrenceId, revision, plan}, bindings)`, then the returned `update` and
`dispose`. Use one host-owned container per occurrence. Revisions are immutable
host identities; an equal revision validates but leaves DOM untouched. A changed
revision replaces only that occurrence. Host occurrence IDs and semantic plan
keys stay separate in navigation context. Read [the integration contract](../docs/HOST_INTEGRATION.md)
before implementing snapshot caching or navigation.

The decoder rejects incomplete and malformed schema-3 plans before display,
including missing `contextRows`; absent parameters are never silently treated
as an empty list. The browser validates supplied structure and scope evidence,
not the mathematical meaning of arbitrary TeX. Shared native/browser contract
fixtures live in `tests/contract`.

The renderer source is TypeScript run directly by Node 24 or newer. KaTeX is
an explicit **Node** dependency; installing the Python wheel does not install
it. For a regular checkout, run `npm ci --prefix web`, then invoke
`node web/render-cli.ts PLAN.json DOCUMENT.html [TRACE.json]` from the project
root. `web/package.json` pins the tested KaTeX version. The generated HTML
embeds its stylesheet and fonts and needs no JavaScript to display math.
The shared KaTeX adapter removes LaTeX vertical-position hints (`[t]`, `[b]`,
`[c]`) only when they immediately follow `aligned`, `alignedat`, `gathered`,
or `array` beginnings. This KaTeX version otherwise prints or rejects those
hints. Canonical formula TeX, navigation fragments, and native PDF input keep
the original option. KaTeX centers the resulting inner alignment vertically;
the browser cannot exactly reproduce LaTeX's requested top or bottom baseline.
The current schema-3 contract supports versions 1–6. Version 3 has ordered declarations in
`blocks`, no duplicated flat index, and explicit field presentation and
declaration introduction records. The renderer displays those selected records;
source docs and formulas remain metadata. Versions 1 and 2 retain their historical
editorial selection through centralized compatibility projection. Version-1 input
is supported only when its `declarations` array exactly agrees with the blocks.
All versions normalize trace paths to `/introduction/signature` and
`/introduction/lead`; old stored trace files therefore need regeneration for
comparison. Update the renderer before sending newly compiled v3 packets.

Version 4 adds typed projection relationships to retained declaration evidence.
Producers use it only for documents containing those relationships; ordinary
documents remain version 3. `projectionRelationshipOf` exposes owner/parent/map
identities after validation, so hosts can place a relationship by occurrence or
offer its retained source. The browser renders the shared `displayBody`; it does
not recognize coercions or generate their mathematical notation. Update host
version negotiation and the renderer together before sending version-4 packets.

Version 5 adds `attachedDeclarations`: a complete owner followed by captioned,
complete subordinate declarations. The browser nests these inside the owner's
section and retains each attachment's context, source, occurrence and navigation.
Use `mountLeanPrint` for such an object packet; `mountDeclaration` still accepts
exactly one declaration. A host that compiles each occurrence independently can
instead place its singleton relationship mount in an owner subsection using the
typed association. Update accepted contract versions and the renderer together.

Version 6 adds comprehension scopes in retained logical evidence and optional
parent `receiver` formulas. Shared planning supplies “such that” from the semantic
scope kind; the browser renders the selected continuation without inferring it
from labels or TeX. An authored parent receiver displays as “Extends Data as data”
and retains its actual constructor-field identity. Display and evidence must
agree, and references must resolve in the original record telescope. Absent
receivers omit the key entirely, including in v6; versions 1–5 reject the new
scope kind and any receiver key. Producers emit v6 only when these additions are
used. Update host version negotiation and both renderers before sending v6 packets.

For a preinstalled compatible KaTeX tree, set `KATEX_MODULE` to the absolute
path of its `dist/katex.js` and `KATEX_CSS` to its `dist/katex.min.css`.
This is how repository tests reuse the existing LiveVerso dependency tree.
The CLI reads CSS and font files from that installation and embeds them in
the resulting HTML, so the output itself has no runtime asset dependency.
It fails if KaTeX is unavailable or cannot parse a mathematical leaf.
Because the output includes KaTeX CSS and fonts, it also embeds the installed
KaTeX package's full `LICENSE` text as an HTML comment after the doctype.
Keep that comment when publishing or transforming the document.

`LEANPRINT_INTERACTIVE_REFERENCES=1` additionally generates controlled
KaTeX `data-lean-ref` spans from typed `Formula.fragments`. The host can call
`attachNavigation` from `web/navigation.ts` and resolve the emitted target
IDs on hover, keyboard focus, or click. Static publication leaves this mode
off and still retains escaped fragment metadata for later interactive use.

For an opt-in host panel, run `npm run --prefix web build:browser`. This is a
build-time use of pinned `esbuild`; the generated
`web/dist/leanprint-runtime.js` contains KaTeX and its font assets, with no
other browser dependency. The bundle is generated and ignored by Git; native
adapters receive its bytes from the caller after the build. Ordinary static
HTML output does not need this bundle. The builder resolves its source and
dependencies from this checkout even when invoked from a different working
directory; from elsewhere, pass the absolute checkout path to `--prefix`.
The bundle starts with the installed KaTeX `LICENSE` text in a preserved JS
banner. Distribute the complete generated file, including that banner, when
embedding it through a native adapter. The builder fails if the matching
installed license file is absent.
Hosts that already publish the matching KaTeX fonts can pass an output filename
and font directory as positional arguments, for example
`node scripts/build_browser_runtime.mjs runtime.js -verso-data/katex/fonts/`.
This keeps all 20 font faces using WOFF2 and omits embedded font bytes. The
directory resolves against the page URL, including its deployment prefix;
the host must serve the matching fonts with its static assets. The default
bundle remains self-contained for standalone and offline use.
An existing compatible installation can instead be selected with
`ESBUILD_MODULE`, `KATEX_MODULE`, and `KATEX_CSS`; no dependency directory is
copied. The native Verso `Interactive.withRuntimeAsset` opt-in helper accepts
the generated bundle text.
This opt-in Manual panel uses the browser renderer for term navigation. The
current native Generic/TeX/PDF emitters do not turn formula fragments into
term-level hyperlinks or call a host resolver.

The bundle exposes `window.LeanPrintRuntime.mountLeanPrint(container, plan,
bindings)`. Call it once per panel with a canonical schema-3 plan and host
bindings such as:

```js
const mounted = window.LeanPrintRuntime.mountLeanPrint(container, plan, {
  resolveLink: (target, context) => hrefFor(target, context) ?? null,
  onPreview: (target, context) => preview(target, context),
  onActivate: (target, context) => open(target, context),
});
// Later: mounted.dispose();
```

`target` preserves the structured declaration or local `bindingId` and
occurrence supplied by the compiler; `context` includes the declaration ID,
occurrence key, formula path and source evidence when available. Each mount
uses only its own callbacks. With no host callbacks or link, formulas and
declarations still display and no navigation destination is invented. A
generated reference marker also carries a per-formula structural fragment
ordinal. This lets two occurrences with the same semantic ID dispatch their
distinct typed `occurrence` values to the right host action or static link;
an older marker without the ordinal is routed only when its ID is unique
within that formula. A
resolved safe link is emitted as a normal `href` for no-JavaScript navigation;
`onActivate`, when supplied, takes control of the click. References without an
`href` become focusable buttons when the host supplies an activation handler;
Enter and Space activate them. Linked references retain native anchor keyboard
behavior. `onPreview` handles hover and keyboard focus. Its context adds
`action` (`hover` or `focus`) and `references`, an innermost-first list of
resolved `{target, element}` pairs. A reader can use the enclosing definition
when a pointer rests over a bound argument such as the subscript in Ωₙ.
Activation continues to select the exact innermost occurrence. The elements
are live DOM anchors, supplied only during navigation; they are not plan data. `dispose()` reveals
the original light-DOM fallback through a slot; an obsolete mount handle
cannot dispose a newer mount.
For a reference that contains another reference or a non-navigable group,
the renderer emits anchors only around parent-owned text fragments that are
complete, simple TeX units. This prevents invalid nested anchors and avoids
changing TeX grouping. Command-shaped parent fragments can remain unlinked;
their typed marker still reaches the host preview/activation callbacks.
Single-declaration panels omit the redundant document H1 by default;
`showDocumentTitle: true` retains it. Supported browsers share one constructed
KaTeX stylesheet across panels, with a style-element fallback elsewhere.

### Compact publication packets

Publications can emit `PlannedDocument.presentationJson` from
`LeanPrint.Core.Presentation`. It fully validates the canonical plan before
producing a packet tagged `format: "leanprint-presentation"` and
`presentationVersion: 1`. The canonical schema and evidence contract are unchanged.
Keep the canonical plan and capture for verification; a display packet is not
canonical evidence.

The packet retains displayed formulas, typed reference fragments, source text,
Lean signatures, context rows, structure fields, macros, glyphs and occurrence
identities. It omits canonical declaration bodies and evidence trees, retaining
small binding inventories for display reference checks. Canonical contract
versions 3–6 are supported. `checkPresentation` validates this separate display
contract; `checkPlan`/`decodePlan` continue to require the full canonical contract.
`renderPlan`, `declarationsOf` and browser mounting accept either input and use
the same renderer, escaping, KaTeX trust checks and navigation handling.

`node tests/contract/check_presentation_parity.mjs` from the repository root checks the
Lean producer against the TypeScript projection and compares rendered HTML and
reference traces on contract fixtures. Pass a publication's `-verso-data`
directory to check its captured canonical plans and report payload byte counts.

### Tests

Run `npm test --prefix web` for the browser renderer and contract unit suites.
They live in `tests/*.test.ts`; shared builders live in `tests/support/`.
`npm run --prefix web test:live-integration` separately exercises the real Lean
compiler and requires the repository compiler build. It also checks fresh
core-only proposition packets through the browser renderer and KaTeX; build
`tests.support.OpenPropositionFixture` before running it directly (the validation
runner prepares this dependency). Chromium checks live in
`../tests/browser/` and run through `test:browser`, `test:fonts`, and `test:types`.
