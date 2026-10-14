# CKN-target and Coarse De Giorgi presentation review

This is a source-backed review ledger, not a replacement golden. Frozen copied
sources are `AnalysisDefsTargets/CKN.lean` (SHA-256
`76f6e243b7b0d4862baf029db3fdc233ba77edf34cbc0bc9a70004eec0f2c38d`),
`CoarseDeGiorgi.lean` (`8f4508119df6dd58de70ae9ffc143ff30ea04987b1d7fe5e79713fc698111517`),
and `CoarseDeGiorgiMathlib.lean`
(`2384fb14100a3faebf87032d511d9bbf0559abaa08235d1564f44e19c48b7a21`)
under `tests/corpus/projects/analysisdefs/AnalysisDefsTargets/`. The compact
goldens remain immutable, and every changed root/field TeX string remains
enumerated by `legacy-visible-text`.

The generic physical-layout allowance accepts only inserted TeX `\allowbreak`
immediately after an unchanged comma, or `\allowbreak\;` immediately after an
unchanged `\cdot`. `_physical_break_only` walks both complete character
streams; changed operands, operators, grouping, names or other whitespace
still fail. The product rule reflects the shared `HMul`/`HSMul` line-break
hint, and never changes the mathematical operator. Three CKN-target and two
Coarse old/new property paths already use the comma rule. PDF and narrow/wide
HTML inspection remain separate full-mode gates.

For long implications, the final Coarse Mathlib export also changes matched
`\left(`/`\right)` pairs to `\Bigl(`/`\Bigr)`. The paired scanner accepts this
only with identical parenthesis glyphs and nesting, unchanged mathematical
tokens, and the narrowly defined comma/product hints. It rejects a missing
partner, changed operand or operator, or a changed delimiter glyph.

| Target and changed surface | Immutable source fact | Review state |
| --- | --- | --- |
| CKN target `HasEnergyRegularityOn` five field bindings and types | `unpack data as ⟨_, _, _, u, Dₓu, p, f, _⟩`, lines 40–55; fresh export retains a long `let` only in legacy inspection evidence. | The `ckn-target-unpack` gate verifies the actual plan: tuple context introduces four distinct component IDs, all five rendered field bodies use their correct component and no unintroduced references. Ten old/new raw bridge strings are separately pinned by full SHA pairs and approved only while that plan audit passes. The raw `let` is not the native/Web field body. |
| CKN target `SuitableWeakSolution.toNSEData` and `suitable` | `extends NSEData Ω I`, then `attribute [tex_name "data"] SuitableWeakSolution.toNSEData` after the structure, lines 72–78. | Fresh overlay export preserves visible `data` for the projection while retaining parent tuple components separately; `parent-projection-alias` passes on the actual plan. |
| Coarse `IsAdmissibleCoefficient.traceIntegrable`/`inverseTraceIntegrable` and `IsWeightedSmoothCore.integrable` | `Integrable … (volume.restrict V)`, lines 73–100, documented in source as $L^1(V)$. | Old `\in L^1(V)` versus fresh “is integrable on $V$” is source-equivalent only after the measure and trace arguments are checked; keep exact strings red pending review. |
| Coarse `IsWeightedSmoothCore.smooth` | `ContDiffOn ℝ (⊤ : ℕ∞) φ V`, line 93 (Mathlib counterpart line 260). | Fresh explicit infinity type marker is source-backed; inspect TeX grouping/size before any exact scoped approval. |
| Coarse `IsWeightedSobolevApproximation` mean and local $L^1$ fields | Authored `φ n x`, `φ m x`, weighted energy and compact-set integral, lines 103–117. | Exact paired delimiter-sizing and character-preserving break hints are approved below; strict PDF layout and visual review remain separate. |
| Coarse $L^p$/$L^q$ theorem parameter types | Authored `((↑d) - 1)` in local boundedness, Harnack and uniform bounds, lines 358–425 and 621–626. | Fresh real-type marker on the explicit coercion is source-backed; exact path/grouping review pending. |
| Coarse `PolynomialSharpnessFamily` interval and exponent fields | `Set.Ioo (0 : ℝ) (1 / 8)`, `Set.Ico (1 / 2 : ℝ) 1`, `Set.Ioi (0 : ℝ)` and explicit real coercions, lines 730–780; Mathlib counterpart lines 891–945. | Typed markers are authorized by these explicit source terms, but only exact named full-string pairs may be approved. Long fields containing several changes remain red until each non-marker change is classified. |
| Mathlib `TestFunctions`/`scalarTestNegativeSobolevSize` root types | Source declares `[NormedSpace ℝ E]` and `[NormedSpace ℝ F]`; fresh phrase “normed vector space over ℝ” changes the old wording. | Exact named predicate phrase and grouping approved below; no blanket phrase substitution. |

The current Coarse source exports have 51/51 and 55/55 old logical tree hashes
exact, and their plans pass source-span and formal declaration inventory checks.
Those facts support the source review but do not approve the remaining visible
strings. This ledger will be updated from the fresh post-migration exports;
stale generated files are not used as approval evidence.

## Final-profile exact source review, 14 October 2026

The regenerated pretty exports have 51 and 55 declarations in the frozen order.
The release comparator now accepts only the following named, whole-string
transformations, after rehashing the exact copied Lean source for each target.
Any additional character change remains a visible-text failure.

- `IsAdmissibleCoefficient.traceIntegrable`, `inverseTraceIntegrable`, and
  `IsWeightedSmoothCore.integrable`: replace the single `\in L^1(V)` suffix
  with `\text{ is integrable on }V`. Each source field explicitly states
  `Integrable … (volume.restrict V)`; the argument before the suffix is
  byte-identical. Both its captured binding and standalone field TeX are
  checked.
- `IsWeightedSmoothCore.smooth`: replace only
  `C^{\infty}_{\mathbb R}(V)` with
  `C^{{\infty}_{(\mathbb N\cup\{\infty\})}}_{\mathbb R}(V)`.
  The source writes `ContDiffOn ℝ (⊤ : ℕ∞) φ V`, so this type marker is
  explicitly authored, and the complete infinity is grouped before its
  subscript.
- `localBoundednessLpLq`, `harnackLpLq`, `weakHarnackLpLq`, and
  `localBoundednessUniform`: replace exactly two, one, one, and one instances
  respectively of `d - 1` with `{d}_{(\mathbb R)} - 1` in their root type
  TeX. The source writes the corresponding coerced `((↑d) - 1)` terms. Fresh
  Mathlib `localBoundednessLpLq` also uses matched fixed-size parentheses and
  a break hint after the unchanged multiplication sign; the complete string
  passes only after the explicit coercion replacement and physical scanner.
- `PolynomialSharpnessFamily`: the six named fields from
  `uniformEllipticity` through `positivePartLpBounds` may mark only the
  source's `Set.Ioo (0 : ℝ) (1 / 8)` interval endpoint. `positivePartHeight`
  also marks the source's `Set.Ico (1 / 2 : ℝ) 1` endpoint;
  `positivePartLpBounds` additionally marks its `Set.Ioi (0 : ℝ)` and
  `Set.Ioc (1 / 2 : ℝ) 1` endpoints and its two `↑d` occurrences.
  `subcriticalPowerDivergence` marks its one `↑d` occurrence. Two comma
  line-break hints in `traceBound` are accepted only by the separate
  character-exact comma rule. Fresh Mathlib `subcriticalPowerDivergence` also
  has five paired parenthesis-size choices and three product break hints,
  checked after its one source-backed `↑d` marker. No unrelated interval,
  exponent, integral, inequality or field content may change.
- `IsWeightedSobolevApproximation.locallyL1Convergent` in both targets and
  `meanEnergyCauchy` in the Mathlib target: replace exactly one, one and two
  corresponding `\left(`/`\right)` delimiter pairs with
  `\Bigl(`/`\Bigr)`. The source declares the same nested implication,
  integral and convergence fields (non-Mathlib lines 109–117, Mathlib lines
  276–285). The checker requires the exact field path, pinned source,
  unchanged parentheses and every other byte equal except separately checked
  physical comma/product breaks. A changed delimiter glyph, reordered term or
  lost parenthesis fails. This fixed-size choice permits a line break inside
  those long fields without changing their grouping.
- `scalarTestNegativeSobolevSize` in both targets and `TestFunctions` in the
  Mathlib target: replace exactly one `F is a normed ℝ-vector space` predicate
  (and also one `E` predicate for `TestFunctions`) with the grouped wording
  `(F is a normed vector space over ℝ)` (respectively `E`). The source declares
  `[NormedSpace ℝ F]` and `[NormedSpace ℝ E]` at the corresponding definition
  signatures (pinned copied `upstream.lean` lines 214–217 and Mathlib target
  lines 66–68, 218–220). The entire old/new root TeX must match after those
  exact substitutions; a changed scalar, predicate, term or grouping fails.

The fresh 51- and 55-declaration Coarse exports pass `legacy-visible-text`
with zero unreviewed differences under these exact rules. The final CKN target
export also passes its nine-declaration visible comparator with 14 exact
reviewed corrections: ten named raw field strings require the independently
verified five-field plan, and the remaining four are exact physical comma
breaks. Its source-authored parent alias and component tuple both pass the
separate actual-plan gate. Any future field text, binder route or source drift
reopens the failure.
