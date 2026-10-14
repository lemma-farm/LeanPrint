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
fails if LuaLaTeX reports an overfull box. The executable decodes canonical
schema-3/contract-version-1 plans with `LeanPrint.Core.Decode`; schema 1 and 2
enter through the existing Lean bridge and planner. Rendering a typed plan
does not need JSON or a CLI. The production PDF path needs LuaLaTeX with
`fontspec`, `luaotfload`, and DejaVu Serif/Sans/Mono. It runs LuaLaTeX twice
without shell escape. Python is only an independent regression oracle.

The TeX tree uses Verso's `TeX.command`, `TeX.environment`, `TeX.seq`, and
`TeX.raw` nodes. Structural prose, headings, condition lists, scoped blocks,
inherited fields, and measured compact rows are emitted as TeX layout. The
compact row is used only if its box width is strictly below the current
`\linewidth` and its height plus depth is no greater than
`2\baselineskip`; otherwise the already planned full scope is printed.
This measurement runs inside the current TeX context, including a narrow
minipage. The semantic trace describes the planned nodes irrespective of
which physical layout TeX chooses.

`packages/verso/tests/RenderTeX.lean` checks typed scope/group traversal,
explicit fallback, special-character escaping, a legitimate registered macro
whose spelling resembles a former placeholder, and repeated declaration
occurrences. A real LuaLaTeX PDF of that test extracted exact `∀ α → ℝ` in
both Lean fallback and prose, and exact `x_<&>$` in prose and code. The
canonical sample at `output/native/sample/` produced a one-page PDF without
missing-glyph or overfull-box warnings. Its ten trace events match the
independent Python renderer exactly. Full target PDF and archived layout
checks are tracked by the target and corpus acceptance suites.
