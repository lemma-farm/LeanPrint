# Install LeanPrint

LeanPrint's authoring, planning, validation, and native TeX command are Lean
programs. The core needs only the pinned Lean toolchain. Verso, Mathlib, Slides,
and ProofWidgets are separate optional packages; installing the core does not
fetch them.

## Core Lean package

Install [Elan](https://github.com/leanprover/elan), then run from the repository
root:

```sh
lake build
```

The repository pins `leanprover/lean4:v4.35.0-rc2` in `lean-toolchain`.
`lake build` builds the `LeanPrint` library and the vendored `LeanTeX` modules
it imports. It does not require Python, Node, Verso, Mathlib, or a TeX
distribution. Import
`LeanPrint.Core.Model` and `LeanPrint.Core.Plan` for the typed document and
plan APIs; compiler and exporter modules are available under `LeanPrint`.

The two core libraries enable Lake's `precompileLibrary`: consumers built or
elaborated through Lake load their native shared libraries. This accelerates
the compiler's metaprograms without native-compiling Mathlib or adding a
runtime dependency. For a standalone Lean file, use `lake lean FILE.lean` to
obtain Lake's module setup and native libraries; `lake env lean FILE.lean` only
sets the environment and can leave project code interpreted.

Custom persistent workers should honor Lake's module setup, including resolved
import artifacts, dynamic libraries and plugins. Native libraries must match
the imported module artifacts and pinned toolchain. Do not infer native loading
from `LEAN_PATH` alone. The [performance report](reviews/EXTRACTION_PERFORMANCE.md)
includes measurements and a reproduction helper for the separate migration
harness. That helper is experimental Python tooling, not part of the host API.

## Native Verso and TeX package

The optional `packages/verso` package pins Verso at
`9f8096e40b31715b1d8d5997f15a0bd832f7e37d`. It provides the
`LeanPrintVerso` library (generic document projection, Manual and Blog
adapters, and opt-in interactive Manual panels) and the `leanprint`
executable. From a normal checkout with network access:

```sh
cd packages/verso
lake update
lake build leanprint
mkdir -p ~/.local/bin
cp .lake/build/bin/leanprint ~/.local/bin/leanprint
```

With `~/.local/bin` on your `PATH`, build any Lean source in a project that
depends on LeanPrint:

```sh
leanprint path/to/File.lean
leanprint path/to/File.lean -o output.pdf
```

The command discovers the enclosing Lake project, builds the source's imports,
and elaborates the original file using that project's compiler and notation.
It writes the complete PDF beside the source unless `-o` supplies a destination.
Intermediate files are temporary; a failed compilation preserves the previous
PDF. No document driver, target registry, or metadata file is required.
LuaLaTeX and the fonts/packages listed below must be installed.
The source project needs the current LeanPrint compiler, including the whole-file
API. The project controls its LeanPrint revision: upgrading this executable does
not upgrade the project's compiler or mathematical profile.

For a host-owned TeX document, import `LeanPrintVerso.TeXBody`. The complete
article wrapper is `LeanPrintVerso.Examples.Article`; the CLI is a maintained
consumer of that example. See [the small PDF example](../examples/pdf/README.md)
and [host integration](HOST_INTEGRATION.md). The browser package for independent
hosts is built with `npm ci --prefix web && npm run --prefix web build` from the
repository root; TypeScript and esbuild are build-only tools.

The build targets only the CLI's imports; `lake build` builds the complete
optional adapter library, including Blog. Lake resolves Verso's own transitive
dependencies. None of these dependencies are added to the root core package.

For embedding hosts, the saved-plan renderer remains available, including the
previous `leanprint-tex` executable name (`lake build leanprint-tex`). Render a
schema-3 planned document with:

```sh
lake exe leanprint-tex render ../../tests/fixtures/sample-plan.json \
  --format tex --output ../../output/native/sample/sample.tex \
  --trace ../../output/native/sample/sample.trace.json --strict-layout
```

The saved-plan `--format pdf` runs **LuaLaTeX twice** and writes companion `.tex` and
`.log` files. It requires a TeX installation with `fontspec`, `luaotfload`,
DejaVu Serif/Sans/Mono and Latin Modern Math fonts, and the LaTeX packages
`geometry`, `microtype`, `xcolor`, `amsmath`, `amssymb`, `breqn`, `fancyhdr`,
`enumitem`, `hyperref`, `needspace`, and `mdframed`. Check the installation with
`kpsewhich breqn.sty` if PDF generation reports a missing package. The native
renderer uses `Verso.Output.TeX` for TeX syntax and
Verso's document extension callbacks for Manual integration. `--trace FILE`
writes ordered traversal events; `--strict-layout` fails on layout diagnostics.
See [native TeX evidence](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/experiments/LEAN_TEX.md).

The binary can also be run directly after the build:

```sh
./.lake/build/bin/leanprint --help
```

Native PDF provides declaration anchors but has no term-level host resolver; it does not bind semantic terms to PDF destinations. Browser navigation is configured per render instance.

The Manual adapter's HTML output registers its own CSS through Verso. Static
mathematics uses the host's KaTeX assets. For opt-in interactive declaration
panels, build `web/dist/leanprint-runtime.js` from the repository root with:

```sh
node scripts/build_browser_runtime.mjs
```

Use compatible installed `ESBUILD_MODULE`, `KATEX_MODULE`, and `KATEX_CSS`
paths. Register that
single asset with `LeanPrintVerso.Interactive.withRuntimeAsset`, then mount each
panel with its own navigation callbacks. The browser bundle is optional; the
native static content remains readable without it. See
[extension APIs](EXTENDING.md) and [historical Verso feasibility evidence](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/experiments/VERSO.md).

## Other optional packages

Build only the profile or host integration you use:

| Package | Additional dependency | Build directory |
| --- | --- | --- |
| `packages/mathlib` | Pinned Mathlib | `packages/mathlib` |
| `packages/analysisdefs` | Mathlib profile and the local AnalysisDefs fixture | `packages/analysisdefs` |
| `packages/slides` | Verso adapter and pinned `verso-slides` | `packages/slides` |
| `packages/proofwidgets` | Pinned ProofWidgets | `packages/proofwidgets` |

For example, `cd packages/slides && lake update && lake build` adds the Slides
dependency only to that package. The Slides adapter has a compiled and browser
checked HTML path; its complete authoring and asset workflow is not yet a
general compatibility claim. The AnalysisDefs package is a local integration
fixture, not a published dependency or part of core installation.

## What was verified here

On 2026-10-15, the core shared-library build and a normal `lake lean` compiler
consumer passed with automatic native loading. The guarded optional
`leanprint-tex` build, strict sample rendering and physical PDF embedding test
also passed after that configuration change. See the
[profiling report](reviews/EXTRACTION_PERFORMANCE.md) for measured benefits and
the validation scope.

On 2026-10-14 with Lean `v4.35.0-rc2`, the root `lake build` passed (25 jobs).
The optional `leanprint-tex` target passed (304 jobs),
`lake exe leanprint-tex --help` exited successfully, and both `lake exe` and
the direct binary rendered the sample to byte-identical TeX and a byte-identical
20-event trace. The full optional `LeanPrintVerso` library build also passed at an earlier checkpoint. After the Core proof-witness repair (`1c03cb5`), the guarded native executable build, direct-binary strict sample and Unicode PDF checks passed again. These package checks do not substitute for the whole-output gates in [VALIDATION.md](VALIDATION.md).

Those optional checks reused an already built LiveVerso dependency tree
through a temporary path manifest rather than downloading another tree:

```sh
python3 scripts/lake_reuse.py \
  --backend /path/to/existing/LiveVerso/backend build leanprint-tex
```

This helper is **only for validation with an existing built checkout**. A
`--no-build` preflight rejects stale upstream targets before a build or exe
command. To check freshness without starting a build, insert
`--preflight-only` before `build`. This invokes only Lake's `--no-build` check;
local LeanPrint targets may be stale, but shared dependency targets must be
current. The helper removes its temporary path manifest on exit and leaves no duplicate
dependency tree. Lake warns that the temporary path entry differs from the
package's pinned Git dependency. The first complete optional-library build
refreshed several VersoBlog build artifacts in that shared dependency tree,
so it is not
evidence of a no-write dependency build. A fresh network install of the
optional package has not been tested here. The normal commands above are the
declared installation path.

With the pinned Verso packages already built, `python3
scripts/check_native_hosts.py` runs the maintained Manual, Blog and literate
fixtures through the shared `scripts/build.py` tree; it does not compile
upstream Verso modules. A built browser bundle also enables its interactive
Manual fixture. The optional `python3 scripts/check_native_slides.py` compiles
the pinned external Slides sources into a temporary source-only checkout, then
uses that same shared builder for LeanPrint's modules. The earlier
AnalysisDefs `LeanPrint.Reference` coexistence probe is available only in the
[historical archive](https://github.com/jaumededios/LeanPrint/tree/codex/feasibility-experiments).

## Interim reference tools

Python 3.11+ and Node are used for migration checks and the interim
schema-3 reference renderers. They are not production prerequisites for the
Lean core or native TeX executable. To install the reference Python wheel:

```sh
python3 -m pip install .
leanprint-reference render plan.json --format tex --output document.tex
```

The historical wheel uses `leanprint-reference` to keep it separate from the
native `leanprint` command. It supports PDF with `pdflatex`, and HTML with
Node 24+ and KaTeX 0.18.10. It has different runtime requirements from the
native LuaLaTeX command. For HTML, install KaTeX in the wheel's web directory
or set `KATEX_MODULE` and `KATEX_CSS` to matching files from one KaTeX
installation. `python3 -m unittest tests.test_install` validates that wheel
and its renderer dependencies in an isolated temporary environment.

The Python inspection/reference renderer reads contracts 1–6, including supplied
editorial groups, attached declarations and parent receiver aliases. It projects
the selected plan and performs limited compatibility checks; the Lean and browser
decoders provide the strict contract validation. Production PDF generation uses
the native Verso executable. Python remains a comparison tool and does not infer
mathematical grouping, scope grammar or restricted bindings.
