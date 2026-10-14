# A PDF host example

This is an example consumer of the supported optional `leanprint-verso` package.
PDF remains a tested output. The example's article layout and LuaLaTeX invocation
are not requirements of LeanPrint, LiveVerso, or a future visual-paper plugin.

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
