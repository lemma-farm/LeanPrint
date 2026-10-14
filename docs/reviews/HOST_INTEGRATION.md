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
