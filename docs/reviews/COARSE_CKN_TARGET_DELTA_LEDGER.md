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

The only generic presentation allowance is an inserted TeX `\allowbreak`
immediately after a comma. `_comma_break_only` checks the entire old and new
character streams, accepting the insertion only when every other byte is
unchanged; changed operands, grouping, names and non-comma breaks still fail.
This currently explains three CKN-target and two Coarse old/new property
paths. A PDF and narrow/wide HTML inspection remain separate full-mode gates.

| Target and changed surface | Immutable source fact | Review state |
| --- | --- | --- |
| CKN target `HasEnergyRegularityOn` five field bindings and types | `unpack data as ⟨_, _, _, u, Dₓu, p, f, _⟩`, lines 40–55; fresh export exposes a long `let` and tuple-projection form where old TeX used `u_data`, `Dxu_data`, etc. | Pending: field variables/route must preserve the authored unpack dependency. No tuple or `let` normalization approved. |
| CKN target `SuitableWeakSolution.toNSEData` and `suitable` | `extends NSEData Ω I`, then `attribute [tex_name "data"] SuitableWeakSolution.toNSEData` after the structure, lines 72–78. | Pinned generated source overlay now moves the selection after that attribute. Re-audit the resulting exact TeX and sidecar after fresh export. |
| Coarse `IsAdmissibleCoefficient.traceIntegrable`/`inverseTraceIntegrable` and `IsWeightedSmoothCore.integrable` | `Integrable … (volume.restrict V)`, lines 73–100, documented in source as $L^1(V)$. | Old `\in L^1(V)` versus fresh “is integrable on $V$” is source-equivalent only after the measure and trace arguments are checked; keep exact strings red pending review. |
| Coarse `IsWeightedSmoothCore.smooth` | `ContDiffOn ℝ (⊤ : ℕ∞) φ V`, line 93 (Mathlib counterpart line 260). | Fresh explicit infinity type marker is source-backed; inspect TeX grouping/size before any exact scoped approval. |
| Coarse `IsWeightedSobolevApproximation` mean and local $L^1$ fields | Authored `φ n x`, `φ m x`, weighted energy and compact-set integral, lines 103–117. | Comma-break-only additions are accepted; changed delimiter sizes in `locallyL1Convergent` remain pending exact visual review. |
| Coarse $L^p$/$L^q$ theorem parameter types | Authored `((↑d) - 1)` in local boundedness, Harnack and uniform bounds, lines 358–425 and 621–626. | Fresh real-type marker on the explicit coercion is source-backed; exact path/grouping review pending. |
| Coarse `PolynomialSharpnessFamily` interval and exponent fields | `Set.Ioo (0 : ℝ) (1 / 8)`, `Set.Ico (1 / 2 : ℝ) 1`, `Set.Ioi (0 : ℝ)` and explicit real coercions, lines 730–780; Mathlib counterpart lines 891–945. | Typed markers are authorized by these explicit source terms, but only exact named full-string pairs may be approved. Long fields containing several changes remain red until each non-marker change is classified. |
| Mathlib `TestFunctions`/`scalarTestNegativeSobolevSize` root types | Source declares normed real vector spaces; fresh phrase “normed vector space over ℝ” changes the old wording. | Formal type unchanged; typography pending. No blanket phrase substitution. |

The current Coarse source exports have 51/51 and 55/55 old logical tree hashes
exact, and their plans pass source-span and formal declaration inventory checks.
Those facts support the source review but do not approve the remaining visible
strings. This ledger will be updated from the fresh post-migration exports;
stale generated files are not used as approval evidence.
