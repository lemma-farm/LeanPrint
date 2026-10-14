# Independent-host integration review

Scope: changes after the publication baseline `2749df7`. Only LeanPrint source
was modified. The user chose three independent packages, with supported optional
LeanPrint adapters and a maintained PDF example rather than a monolithic app.

## Review findings and dispositions

| Finding | Disposition |
| --- | --- |
| G1: duplicated full-document evidence/transport | Preserve the existing versioned contract for this handoff. Hosts can compile one explicit declaration; evidence-separated publication transport needs a later matched native/browser version change. No claim that the 293.5 MB document has been fixed. |
| G2: subprocess compilation and whole-panel replacement | Add an in-process Lean declaration API and per-occurrence mount/update API. LiveVerso owns its existing worker and must still perform the actual migration and latency benchmark. |
| G3: browser silently accepts missing parameters | Strict runtime decoder, no default empty context rows, independently accepted valid fixtures and 25 shared malformed cases rejected by both native and browser paths. |
| G4: historical extraction bridge on the production path | Place it behind the public typed compiler API; batch and embedded selection share extraction and checked planning. Direct typed extraction remains future work. |
| G5: field styling/placement regression | Blue sans-serif normal-weight captions and label-adjacent inline fields; Chromium geometry/style assertions and inspected KdV views. |
| Host identity must survive unrelated edits | Host occurrenceId and revision are distinct from Lean names and structural plan keys; tested repeated inclusions, no-op updates, callbacks and preserved neighboring DOM. |
| TeX helper mixes adapter and article policy | Extract TeXBody with native embeddable output and component style; Examples.Article owns class/fonts/geometry/header. RenderTeX preserves the previous convenience API. |
| Constructed stylesheets and event checks use the wrong realm | Independently reproduced iframe failure; per-document stylesheet ownership and event constructors; real-browser iframe regression passes. |
| Public TypeScript sources require special consumer flags | Emit standalone declarations with the standard pinned TypeScript compiler; packed strict NodeNext consumer passes without allowImportingTsExtensions or skipLibCheck. |

The contract implementation was reviewed independently against Lean's
Decode/Validate/Plan invariants. It validates supplied structure/evidence; neither
decoder proves arbitrary TeX equivalent to a Lean expression or recomputes the
producer's mathematical planning decisions. The copied schema declarations in
the browser are a versioned wire boundary, not another Lean mathematical printer.

The compiler and TeX separation were independently reviewed for dependency
direction and snapshot preservation. Snapshot values are trusted in-process
state, obtained through capture APIs; they are not serialized editor sessions.
Root review additionally checked package exports, a packed external consumer,
native artifact parity, and the documented example. No blocking finding remains
within this integration scope.

## Reproduction

```sh
lake build
lake env lean tests/compiler/DeclarationAPI.lean
lake env lean tests/compiler/CompactLambda.lean
lake env lean tests/compiler/NotationApplicability.lean
npm ci --prefix web
npm run --prefix web build
npm test --prefix web
npm run --prefix web test:types
npm run --prefix web test:live-integration
node scripts/check_contract_parity.mjs
node scripts/test_browser_mount.mjs
python3 tests/test_render.py
python3 scripts/validate.py --quick
```

Native contract parity requires the built optional `leanprint-tex` executable
(`LEANPRINT_TEX` can select it). Browser checks use a separately installed
Playwright/Chromium validation environment. `PLAYWRIGHT_MODULE`, `ESBUILD_MODULE`,
`KATEX_MODULE`, and `TYPESCRIPT_MODULE` can reuse compatible existing installations.
These tests do not copy dependency/build trees. Package testing copies only the
small packed browser artifact into a temporary consumer and removes it afterward.

The optional adapter can be built normally in `packages/verso`. On this machine
the guarded `experiments/verso/lake_reuse.py` helper reused the already-built
pinned dependencies, refusing shared dependency rebuilds. The native body test is
`packages/verso/tests/TeXEmbedding.lean`; run it with `lake env lean --run` from the
optional package. The complete example and PDF commands are documented in
`examples/pdf/README.md`.

All ten existing `output/targets/*/plan.json` documents were freshly rendered
through the updated native executable to a temporary directory; resulting TeX
bytes and decoded traversal traces matched every corresponding existing
artifact. Temporary results were removed. This establishes refactor parity
without claiming a fresh full PDF corpus run or new editor performance numbers.

No new runtime dependencies or upstream Verso source changes were introduced.
The existing LeanTeX attribution remains in NOTICE and docs/ATTRIBUTION.md; the
browser package includes the repository license/notice and its generated KaTeX
license banner. TypeScript is build-only and is not bundled into the runtime.

## Corrections after the LiveVerso review of `de3bbd8`

The prior checks missed two real composition failures: selecting a definition
changed the theorem printer's vocabulary, and two independently rendered
occurrences shared TeX labels. The user supplied the reproductions from the
LiveVerso reviewer; they are now regression tests.

| Finding | Correction and evidence |
| --- | --- |
| Output selection changes notation/fallback | `PresentationContext` supplies a frozen environment, options and explicit vocabulary. Requests only choose emitted occurrences. `PresentationContext.lean` checks singleton/batch/order/repetition, fallback counts and diagnostics, scoped notation, late registration, and legacy batch behavior. |
| Independent fragments collide and restart numbering | Host namespace and continuation offsets on `TeXBody`, `Examples.Article` and `RenderTeX`; safe label helpers and distinct hyperref destinations. Real two-pass PDF regression checks duplicate theorem inclusions, labels, destinations and visible numbers. |
| General plans can repeat selection keys when selection inventory is unknown | Astra cross-review reproduced this lower-level case. The renderer now rejects duplicate resolved anchors within an operation, with a nested section/inclusion regression; it does not invent new host IDs. |
| Mount pipeline repeats strict validation | Pass an operation-local checked result to internal projection. Public ingress validates once per call, including equal-revision updates. Counted-access tests cover pure rendering, initial mounting, changed updates and no-op updates; mutable objects are never trusted across calls. |
| Only small selected declarations measured | Three actual 3–4 MB Navier declarations measured by phase using public Lean stages and actual browser projection/KaTeX/DOM. [Measurements](DECLARATION_PERFORMANCE.md) include raw samples, hashes, environment and limits. |

Sol independently reviewed presentation-context isolation and timing boundaries;
Astra independently reviewed the browser and TeX changes. Sol identified that
compiler totals exclude request capture as well as import/context setup; the
methodology now says so. Repeated extraction generates fresh local Lean binding
IDs, so byte equality between samples is not promised. Per-sample byte counts
and the final browser packet's SHA-256 are recorded instead. Local binding IDs
remain packet-scoped evidence, as documented in the host contract.

Current verification: 52 Node tests; 27 shared native/browser contract cases;
29 Chromium mounting/style/iframe/validation-count checks; packed external
TypeScript and JavaScript consumers; actual unsaved-buffer integration; compiler
fixtures; optional native build and embedding tests; 5 architecture and 32
corpus checks. Default TeX and traces were compared with the pre-change native
executable for Unicode, full Navier–Stokes and CKN, with exact equality. The
full physical publication suite was not rerun.

Additional reproduction commands from the project root, using the existing
pinned validation harness and dependencies:

```sh
python3 scripts/build.py tests/compiler/PresentationContext.lean
python3 scripts/build.py experiments/performance/DeclarationPhases.lean
node scripts/measure_declaration_phases.mjs
```

The mathematical fixture needs `LeanPrint.Mathematics`; the ordinary root
Lean-only dependency tree is intentionally insufficient. Configure browser
module paths as above. The physical embedding regression can reuse the same
local optional runtime without copying dependency trees:

```sh
python3 - <<'PY'
import sys, subprocess, json
from pathlib import Path
sys.path.insert(0, 'scripts')
import build
from validation_environment import with_optional_tex_runtime
env = with_optional_tex_runtime(build.environment(), Path.cwd())
env['LEAN_PATH'] = str(Path('packages/verso/.lake/build/lib/lean').resolve()) + ':' + str(Path('.lake/build/lib/lean').resolve()) + ':' + env['LEAN_PATH']
env['LEANPRINT_EMBEDDING_COMMAND'] = json.dumps(['lean', '--run', str(Path('packages/verso/tests/TeXEmbedding.lean').resolve())])
raise SystemExit(subprocess.run(['python3', 'tests/test_native_embedding.py'], env=env).returncode)
PY
```

The physical test uses a temporary directory and removes it on exit. It fails
explicitly when its required compiler command or TeX runtime is unavailable.
