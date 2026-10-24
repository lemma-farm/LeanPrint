# Annotated mathematical examples

Read the generated PDFs on GitHub:
[Coarse De Giorgi](https://github.com/lemma-farm/LeanPrint/releases/download/examples-2026-10-22/CoarseDeGiorgi.pdf)
and [CKN](https://github.com/lemma-farm/LeanPrint/releases/download/examples-2026-10-24/CKN.pdf).
The [CKN update](https://github.com/lemma-farm/LeanPrint/releases/tag/examples-2026-10-24)
and [original example release](https://github.com/lemma-farm/LeanPrint/releases/tag/examples-2026-10-22)
record their snapshot revisions and checksums. The original release also includes
a compact Hölder seminorm example. These PDFs do not require a local build to read.

These are ordinary Lean source files in a small Lake project. They require
**LeanPrint and Mathlib only**. No AnalysisDefs checkout, access permission,
export wrapper, or document driver is needed.

With LeanPrint's [PDF command installed](../../docs/INSTALL.md), run:

```sh
cd examples/papers
lake update
lake exe cache get
leanprint CKN.lean
leanprint CoarseDeGiorgi.lean
leanprint Holder.lean
```

The last three commands produce PDFs beside their sources. `lake build` checks
all three Lean files without producing PDFs. This
project uses the mathematical profile from the same LeanPrint checkout.

| Source | Contents |
| --- | --- |
| [Holder.lean](Holder.lean) | A short imported Mathlib definition, showing notation, ordered context and a constrained infimum. |
| [CKN.lean](CKN.lean) | A self-contained, three-dimensional formulation of the Caffarelli–Kohn–Nirenberg statements, with local definitions and presentation annotations. The three final theorem proofs use `sorry`; this is a rendering example, not a verified proof of CKN. |
| [CoarseDeGiorgi.lean](CoarseDeGiorgi.lean) | Coarse De Giorgi regularity and sharpness, including the required geometry and analytic definitions. Target propositions are definitions, not claimed proofs. |

The CKN example is a standalone formulation, not the separate, dimension-
parameterized AnalysisDefs library document. The historical sources under
`tests/corpus/` remain immutable comparison fixtures; these files are the
maintained examples to read, edit, and run.
CKN uses `@[renders_transparently]` for Lean aliases of mathematics already
handled by the shared profile. `@[tex]` declarations, `#render Rpar`, and the
coordinate-map/measure `#render_group` select the mathematical document;
the Borel instances remain ordinary Lean setup.
The scalar type-display option suppresses redundant scalar subscripts, without
changing the expressions or their source evidence. See the
[CKN presentation review](../../docs/reviews/CKN_PRESENTATION.md) for the diagnosis
and checks.

## Origins

CKN retains Scott Armstrong and Vlad Vicol's Apache-2.0 attribution. It was
adapted from the frozen standalone source
`tests/corpus/analysisdefs/examples/CKN.lean` (SHA-256
`7304e00dde52607b7566d9500237c29f584efb8042b45be0c543590f40736825`):
the generic Mathlib presentation import replaces the downstream profile,
selection occurs after projection annotations, and legacy export commands are
removed. The maintained example also uses transparent aliases and Mathlib’s
scoped smoothness notation. Type inference and a named domain argument replace
redundant whole-expression type ascriptions in the Hausdorff measure definition.
All 18 declaration types, definition bodies, and structure constructor types
were checked for definitional equality against the previous source (renaming
only the comparison namespace).
The parabolic measure now factors the same map through a named homeomorphism.
Its defining presentation shows both metric spaces, and the shared profile
explains the snowflaked metric at its definition. This adds one declaration
without changing any of the preceding 18 declarations mathematically.

CDG comes from AnalysisDefs' `AnalysisDefsTargets/CoarseDeGiorgiMathlib.lean`
at revision `09234d0`. It already defines its required vocabulary locally and
uses only Mathlib and LeanPrint imports. The source records its upstream
CoarseDeGiorgi challenge comparator and revision. See the retained
[AnalysisDefs notice](../../tests/corpus/licenses/analysisdefs/NOTICE.md),
[source licenses](../../tests/corpus/licenses/analysisdefs/LICENSES/), and
[attribution inventory](../../docs/ATTRIBUTION.md).
