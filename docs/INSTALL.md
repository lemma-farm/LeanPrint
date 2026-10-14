# Install and runtime dependencies

The `leanprint` Python wheel is an interim reference and test renderer for an
already exported schema-3 plan; it is not the primary production authoring
interface. The wheel includes the Python TeX renderer and the TypeScript HTML renderer under
`share/leanprint/web` in the Python environment. It does not include Lean,
Mathlib, Verso, KaTeX, a browser, or a TeX distribution.

Build and install with Python 3.11 or newer. Building from source requires a
PEP 517 frontend and setuptools 68 or newer. The Python renderers use only the
standard library at runtime:

```sh
python3 -m pip install .
leanprint render plan.json --format tex --output document.tex
```

PDF output additionally requires `pdflatex` on `PATH` and the TeX packages
`geometry`, `microtype`, `xcolor`, `amsmath`, `amssymb`, `fancyhdr`, `enumitem`,
`hyperref`, `needspace`, and `mdframed`. The command runs `pdflatex` twice and
keeps a `.log` beside the PDF if compilation fails:

```sh
leanprint render plan.json --format pdf --output document.pdf
```

HTML output requires Node 24 or newer and KaTeX 0.18.10, including its CSS
and fonts. Install the npm dependency into the installed wheel's web directory
so Node can resolve it relative to the packaged script:

```sh
LEANPRINT_WEB="$(python3 -c 'import sys; print(sys.prefix + "/share/leanprint/web")')"
npm install --prefix "$LEANPRINT_WEB" --omit=dev
leanprint render plan.json --format html --output document.html
```

When KaTeX is already installed elsewhere, set `KATEX_MODULE` to its
`dist/katex.js` and `KATEX_CSS` to its `dist/katex.min.css`. The HTML command
embeds the CSS and referenced font files into the output; both paths must
belong to the same KaTeX installation. A missing dependency produces a
diagnostic naming `KATEX_MODULE` or `KATEX_CSS` and exits nonzero.

All formats reject unsupported plan schema versions. Use `--trace PATH` to
record the renderer's actual traversal events as JSON; TeX, PDF, and HTML
traces should agree for the same plan. `python3 -m unittest tests.test_install`
builds a wheel from a small temporary source copy, installs it in an isolated
virtual environment, renders all three formats from outside the checkout, and
checks version rejection and missing dependency errors. Its temporary files
are removed when the test exits.
