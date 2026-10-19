# The article host

[Article.tex.jinja](Article.tex.jinja) owns the document class, package ordering,
page geometry, title placement, and body placement. [Article.sty](Article.sty)
owns article headers and continuation labels. [Article.lean](Article.lean)
supplies the typed inputs and leaves mathematical rendering to `TeXBody`.
Both text assets are embedded when Lean builds the package; installations need
no extra template files or Python runtime. Lake tracks both files as build inputs.

The template uses the **variable-only subset of
[Jinja](https://jinja.palletsprojects.com/en/stable/templates/#variables)**:
`{{ variable }}`.
Whitespace around variable names is optional. Unknown variables, incomplete
slots, expressions, filters, Jinja blocks and Jinja comments are errors.
Use normal LaTeX `%` comments. Compute conditionals and repeated content in
Lean, then pass the resulting `Verso.Output.TeX` as a slot. Inserted content is
never interpreted as another template.

| Slot | Supplied value |
| --- | --- |
| `body_size` | Validated 10, 11, or 12 point size |
| `main_font`, `sans_font`, `mono_font` | Complete font-selection commands |
| `presentation_packages` | The plan's canonical TeX preamble |
| `component_style` | The reusable `TeXBody.defaultStyle` |
| `article_style` | The article header and page-layout support |
| `running_headings` | The command disabling headings, or empty output |
| `registrations` | Declaration continuation metadata with host-resolved labels |
| `title` | Escaped document title |
| `body` | The rendered mathematical body |

Keep the preamble/support slots before `\begin{document}` and the body inside
it. Slots are typed TeX, not unescaped user strings: the host escapes titles
and preserves the canonical body. The template controls layout, not selection,
mathematical interpretation, or trace evidence.

Hosts can pass an alternative template as the final argument to
`Article.renderWithTrace` or `Article.render`. For example:

```lean
Article.renderWithTrace planned options style (include_str "MyArticle.tex.jinja")
```

When embedding a template, register its file as a Lake `input_file` dependency
of the consuming library, as in this package's `lakefile.toml`.

The same template works with actual Jinja using serialized TeX slot values:

```python
from jinja2 import Environment, StrictUndefined

environment = Environment(
    autoescape=False, undefined=StrictUndefined, keep_trailing_newline=True)
tex = environment.from_string(template).render(values)
```

This is syntax compatibility for the documented subset, not a full Jinja
implementation. No Jinja package is needed by LeanPrint. A host needing the
full language can use Jinja itself around the public TeX body API.

`packages/verso/tests/TeXTemplate.lean` checks errors, escaping, repeated slots,
and opaque insertion. `tests/test_tex_template.py` compares the complete default
template with real Jinja; Jinja is used only for this compatibility check.
