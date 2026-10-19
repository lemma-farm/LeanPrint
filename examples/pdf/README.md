# A PDF host example

For complete mathematical source files, see the standalone
[CKN and Coarse De Giorgi examples](../papers/README.md).

This is an example consumer of the supported optional `leanprint-verso` package.
PDF remains a tested output. The example's article layout and LuaLaTeX invocation
are not requirements of LeanPrint, LiveVerso, or a future visual-paper plugin.

For a complete source file, use the installed command:

```sh
leanprint path/to/File.lean
```

It discovers the Lake project and writes `File.pdf`. This directory is only an
example for hosts embedding the adapter themselves; ordinary PDF builds do not
need an example driver.

## Small standalone example

From `packages/verso`, with the dependencies in `docs/INSTALL.md` installed:

```sh
lake build
lake env lean ../../examples/pdf/Main.lean
cd output
lualatex -interaction=nonstopmode -halt-on-error -no-shell-escape example.tex
lualatex -interaction=nonstopmode -halt-on-error -no-shell-escape example.tex
```

`Main.lean` compiles one named theorem in-process and writes its canonical plan
and complete TeX document. It uses the example article wrapper. The existing
`leanprint-tex` command provides the same wrapper for saved plans, including
layout diagnostics, traces, and two-pass PDF compilation.

For a host-owned document, import `LeanPrintVerso.TeXBody` and call
`renderWithTrace planned`. Insert its `body : Verso.Output.TeX` into the host's
document environment. Include the plan's `assets.texPreamble` and the documented
component support style (`TeXBody.defaultStyle`) in the host preamble; load the
packages listed on that declaration. This projection assumes an AMS-compatible
math environment and supplies layout commands, not a document class, fonts,
page geometry, title, or running header. The example in
`LeanPrintVerso.Examples.Article` shows a complete assembly.

Single declarations and extracted `PrintStatement` fragments use the same
internal row spacing as the article. The component resets paragraph spacing
locally; a host's prose `\parskip` is preserved outside it. Hosts can adjust
`\PrintRowSep` (3pt by default) without changing logical scope or mathematics.

When composing independently compiled fragments, pass a nonempty
`TeXBody.Options.anchorNamespace` and unique host occurrence IDs. Continue
numbering with `nextDeclarationOffset` and `nextSectionOffset` from the preceding
result. The default empty namespace is for a single complete plan; structural
keys from independent plans may coincide. See the
[composition contract](../../docs/HOST_INTEGRATION.md#compose-independent-tex-fragments)
for label resolution, host uniqueness obligations and PDF reference limits.
`packages/verso/tests/TeXEmbedding.lean` compiles the same theorem twice and embeds
both fragments in a host-owned document; `tests/test_native_embedding.py` checks
their labels, actual PDF destinations and visible numbering after two TeX passes.

For Verso Manual or another supported genre, prefer that genre's public
LeanPrint adapter: it lets Verso own the surrounding document and extension
dispatch. Using `Verso.Output.TeX` in this standalone article example does not
mean it runs the complete Manual document pipeline.

The article defaults to Latin Modern text with the existing Unicode fallback,
section running heads, and declaration continuation heads. Hosts using the
example directly can pass `Article.Style` for font family, 10/11/12 point body
size and running headings. `TeXBody.Options.compactRows` controls physical
scope, implication and field joins. `wrapRows := true` lets these compact rows
flow across lines at normal text and mathematical breakpoints, useful in proofs.
The default (`false`) requires the compact row to fit on one line. Both modes
expand tall mathematics and never shrink it to force a fit. Neither mode joins
across a semantic boundary that the shared plan has kept separate.
These typed adapter options do not change
which formulas or descriptions the shared plan selects.

Prose supports text, backticked code and explicitly dollar-delimited math.
Whitespace cleanup preserves paragraph breaks and leaves authored math and
literal source untouched; code identifiers can break after dots and underscores.
This is a small existing authoring convention, not a Markdown implementation.

## Aesthetic specification

The article wrapper is a readable
[LaTeX/Jinja template](../../packages/verso/LeanPrintVerso/Examples/Article.tex.jinja).
Its [template guide](../../packages/verso/LeanPrintVerso/Examples/README.md)
describes the slots, custom wrappers, and Jinja compatibility.

The example CLI accepts a partial JSON specification with `--spec FILE.json`.
The [bundled example](article-style.json) spells out the physical defaults:

```json
{
  "body": {"compactRows": true, "wrapRows": false},
  "article": {
    "fontFamily": "latinModern",
    "bodySize": 11,
    "runningHeadings": true
  }
}
```

From `packages/verso`:

```sh
lake exe leanprint-tex render ../../tests/fixtures/sample-plan.json \
  --spec ../../examples/pdf/article-style.json \
  --format pdf --output ../../output/example.pdf --strict-layout
```

`fontFamily` also accepts `dejavu`; `bodySize` accepts 10, 11 or 12.
`compactRows: false` uses expanded scope, implication and field layout. Atomic
list items still measure their formulas to align short formulas with the bullet
and expand tall or wide formulas. Omitted settings use
typed defaults; unknown keys and wrong types are errors. JSON uses Lean's
existing parser, so this adds no configuration dependency. YAML is not parsed.
For proof paragraphs, use `"body": {"wrapRows": true}`; `compactRows: false`
overrides wrapping. Formula content, references and the semantic trace remain
identical. Long indivisible mathematical objects still need their own notation
or a display layout; wrapping does not scale or rewrite them.

Shared content policy is an optional separate `presentation` object, for example
`"presentation": {"fieldDescriptions": "display"}`. It accepts the fields of
`Core.Policy`, including shared labels. The default `sourceOnly` retains field
docs as evidence without displaying them. This policy applies only when the
input is source schema 1/2 and must be supplied before planning. The CLI rejects
any `presentation` override on an existing schema-3 plan; a renderer cannot
silently replan a saved document. Physical `body`/`article` settings work with
both source input and saved plans.

`preferDescription` instead uses each authored field description as its visible
introduction, falling back to the field name when no description exists. It is
useful for publication PDFs with prose field labels. The source-file CLI uses
`display`, keeping each new field's name alongside its description and formula.
Neither choice changes the core default.
