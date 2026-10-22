# Hölder seminorm presentation

The reproduction compiles Mathlib's actual `eHolderNorm`, with the two local
annotations used in CKN: expand `HolderWith`, and display the seminorm as
`[f]_{C^r(X)}`. No mathematical definition is copied or changed.

Previously, its six context entries formed Parameters / Hypotheses / Parameters,
and the infimum occupied three rows with additional 5 pt and 2 pt gaps. The
shared planner now uses one “Given” context when the categories interleave.
Its ordered binding list is unchanged. Ordinary parameter/hypothesis headers
keep their existing labels.

The Mathlib printer uses `inf {C ∈ domain | condition}` when the objective is
the bound variable (including its standard scalar inclusion), and
`inf {objective | variable ∈ domain, condition}` otherwise. This applies to
one constrained variable with a short-height objective. Longer telescopes
and tall objectives retain the optimization layout, using normal row spacing.
This is a structural choice, not a declaration-name check or a TeX-length
threshold. Typed `Tex` fragments retain the original semantic owners. Neither
the PDF adapter nor LiveVerso needs a special case.

## Validation

- `tests/ContextRows.lean`: dependent parameter/proof/parameter order, neutral
  heading override, empty and ordinary contexts, strict native decoding. A
  deliberately reordered dependent context fails validation.
- `tests/presentation/HolderExtremum.lean`: the actual declaration, six context
  entries including both metric-space hypotheses, expanded Hölder condition,
  no fallback, native decoding, and navigation fragments.
- `tests/presentation/VariationalScope.lean`: sum operand grouping, longer telescopes,
  supremum, mixed extrema, tall objectives, and a proof-dependent objective.
  Binder introductions and repeated uses retain the same local identities.
- Strict native PDF generation: the complete defining equation fits on one
  line. Canonical TeX agrees with the PDF input and renderer trace. Source
  metadata, Lean type, documentation and sorry status match the baseline.
- Chromium at 1200, 700 and 360 px: all navigation markers respond to both
  hover and click; parameter targets and canonical formula traces survive.
  No page overflow or KaTeX errors. The equation fits at 700 and 1200 px.
- The existing Node suite passed 181 tests; the existing core Lean checks passed.

At 360 px, the complete formula remains horizontally scrollable. This change
does not add responsive alternatives inside a fenced KaTeX expression. The
check verifies that its right end remains reachable; it does not claim a fully
wrapped mobile presentation. Full corpus PDFs were not regenerated for this fix.

## Reproduce

With the repository's existing dependency artifacts available:

```sh
mkdir -p output/holder-review
LEANPRINT_HOLDER_PLAN=output/holder-review/after.json \
  python3 scripts/build.py tests/presentation/HolderExtremum.lean
python3 scripts/build.py tests/ContextRows.lean tests/presentation/VariationalScope.lean tests/Core.lean
leanprint render output/holder-review/after.json --format pdf \
  --output output/holder-review/after.pdf --strict-layout
node tests/browser/holder.mjs output/holder-review/after.json output/holder-review
npm test --prefix web
```

Use a CLI rebuilt from this revision. The browser check uses installed
Playwright, esbuild and KaTeX; `PLAYWRIGHT_MODULE`, `ESBUILD_MODULE` and
`KATEX_MODULE` can select existing installations. Validation adds no production
dependency. Screenshots and reports stay in the ignored output directory.
