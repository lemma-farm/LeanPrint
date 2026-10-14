# Native Lean/Verso TeX renderer

`LeanPrintVerso.RenderTeX.renderWithTrace` consumes a validated, typed
`LeanPrint.Core.PlannedDocument` and returns a `Verso.Output.TeX` tree plus an
ordered JSON trace. `render` returns the serialized TeX. The renderer uses the
plan's chosen `displayBody`, context rows, labels, fields, equation parts, and
occurrence keys. It does not reconstruct mathematical scopes from rendered
TeX or Lean names. Formula leaves remain TeX; an explicit `leanFallback` is
printed as escaped Lean source. TeX command spelling is never treated as an
unsupported-formula sentinel. Navigation fragments remain plan metadata;
link targets require a host resolver rather than a fixed address in a PDF.

The standalone executable is `leanprint-tex` (`packages/verso/Main.lean`):

```sh
leanprint-tex render PLAN.json --format tex --output document.tex --trace trace.json
leanprint-tex render PLAN.json --format pdf --output document.pdf --trace trace.json
```

PDF mode also writes `document.tex` and `document.log`. `--strict-layout`
fails if LuaLaTeX reports an overfull box or a missing character. The executable
decodes canonical schema-3/contract-version-1 and -2 plans with `LeanPrint.Core.Decode`;
schema 1 and 2 enter through the existing Lean bridge and planner. Rendering a typed plan
does not need JSON or a CLI. The production PDF path needs LuaLaTeX with
`fontspec`, `luaotfload`, `breqn`, DejaVu Serif/Sans/Mono, and Latin Modern Math. LuaOTFLoad
uses DejaVu Sans and Latin Modern Math as font fallbacks when the primary text
face lacks a Unicode symbol; the renderer does not substitute source text.
It runs LuaLaTeX twice without shell escape. Python is only an independent
regression oracle.

The TeX tree uses Verso's `TeX.command`, `TeX.environment`, `TeX.seq`, and
`TeX.raw` nodes. Structural prose, headings, condition lists, scoped blocks,
inherited fields, and measured compact rows are emitted as TeX layout. The
compact row is used only if its box width is strictly below the current
`\linewidth` and its height plus depth is no greater than
`2\baselineskip`; otherwise the already planned full scope is printed.
This measurement runs inside the current TeX context, including a narrow
minipage. The semantic trace describes the planned nodes irrespective of
which physical layout TeX chooses. The native TeX prefix uses `breqn` for oversized formulas; a document asset
can explicitly provide a different display macro. The renderer keeps the
selected formula unchanged and never shrinks it.
Nested scopes use one outer breakable frame and nested list insets, tracked by
the renderer's own scope depth counter. A public `\Needspace` reservation
keeps each top-level scope introduction with the first framed line.
Row bodies are ordinary paragraphs, allowing long exact Lean source to cross
page boundaries. Lean identity and field names retain
the pinned blue `leanname` color; field captions use regular sans serif.
Section headings are measured with their first actual block, including through
nested sections and inclusions. When both fit on a page, they stay together;
when their combined height exceeds a page, the section starts on a fresh page and
its breakable content may continue. An indivisible item taller than the
remaining page cannot share a page with every preceding heading.
Full Lean fallback text gains invisible break opportunities between complete
source characters. Verso escapes each character first, preserving Unicode and
special characters without adding visible hyphens or rewriting the source.

`packages/verso/tests/RenderTeX.lean` checks typed scope/group/assumption traversal,
explicit fallback, special-character escaping, a legitimate registered macro
whose spelling resembles a former placeholder, and repeated declaration
occurrences. A real LuaLaTeX PDF of that test extracted exact `∀ α → ℝ` in
Lean fallback, a declaration comment, and prose, and exact `x_<&>$` in prose,
code, and literal source. A nested relative PDF output was also produced from
a separate working directory. The canonical five-declaration sample at
`output/native/sample/` produced a one-page PDF without missing-glyph or
overfull-box warnings. Its 20 trace events match the independent Python
renderer exactly. The native renderer passed all 25 archived TeX layout
assertions, including a no-overflow long formula and a nine-scope, 90-leaf
theorem spanning five PDF pages. Two additional native PDF pagination probes
cover a section with a measured first declaration near a page boundary and a
breakable first declaration spanning several pages. The optional Lake
leanprint-tex executable builds from the pinned Verso dependency graph and
renders the canonical sample reproducibly with zero overfull or missing-glyph
warnings. Full target PDF checks are tracked by the target acceptance suite.
