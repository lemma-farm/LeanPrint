# Static HTML renderer dependency

The renderer source is TypeScript run directly by Node 24 or newer. KaTeX is
an explicit **Node** dependency; installing the Python wheel does not install
it. For a regular checkout, run `npm ci --prefix web`, then invoke
`node web/render-cli.ts PLAN.json DOCUMENT.html [TRACE.json]` from the project
root. `web/package.json` pins the tested KaTeX version. The generated HTML
embeds its stylesheet and fonts and needs no JavaScript to display math.

For a preinstalled compatible KaTeX tree, set `KATEX_MODULE` to the absolute
path of its `dist/katex.js` and `KATEX_CSS` to its `dist/katex.min.css`.
This is how repository tests reuse the existing LiveVerso dependency tree.
The CLI reads CSS and font files from that installation and embeds them in
the resulting HTML, so the output itself has no runtime asset dependency.
It fails if KaTeX is unavailable or cannot parse a mathematical leaf.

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
HTML output does not need this bundle. The command resolves its source and
dependencies from this checkout even when invoked from a different working
directory.
An existing compatible installation can instead be selected with
`ESBUILD_MODULE`, `KATEX_MODULE`, and `KATEX_CSS`; no dependency directory is
copied. The native Verso `Interactive.withRuntimeAsset` opt-in helper accepts
the generated bundle text.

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
resolved safe link is emitted as a normal `href` for no-JavaScript navigation;
`onActivate`, when supplied, takes control of the click. References without an
`href` become focusable buttons when the host supplies an activation handler;
Enter and Space activate them. Linked references retain native anchor keyboard
behavior. `onPreview` handles hover and keyboard focus. `dispose()` reveals
the original light-DOM fallback through a slot; an obsolete mount handle
cannot dispose a newer mount.
Single-declaration panels omit the redundant document H1 by default;
`showDocumentTitle: true` retains it. Supported browsers share one constructed
KaTeX stylesheet across panels, with a style-element fallback elsewhere.
