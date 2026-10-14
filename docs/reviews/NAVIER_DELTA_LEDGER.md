# Navier–Stokes legacy presentation review

The frozen source is `tests/corpus/projects/analysisdefs/AnalysisDefsTargets/NavierStokes.lean`
(SHA-256 `fcec3e4b832751455f3275c8afe1d9f74fee16db181818fd8d57f47b1ccfb5ca`).
The independent compact snapshot records all 873 ordered declarations, 937
fields, exact Lean types and captured root/field TeX. The current old logical
presentation hashes match **873/873**; whole-entry JSON hashes differ because
the new export carries typed transport metadata. The latter remain a reported
diagnostic, not a mathematical parity assertion.

Two field TeX differences correct a stale source capture, with exact
old/new strings and a code-enforced source assertion:

| Declaration.field | Frozen TeX → current TeX | Copied-source evidence |
| --- | --- | --- |
| `PrimaryRepresentatives.ReferenceCone.theta_neg` | `g_{x} < 0` → `g_{0} < 0` | `structure ReferenceCone … (g : Plane)` has `theta_neg : g 0 < 0`, lines 15707–15711. |
| `PrimaryRepresentatives.ReferenceCone.opening_pos` | `0 < 2 \cdot F \cdot g_{x} + \lVert g\rVert^{2}` → `0 < 2 \cdot F \cdot g_{0} + \lVert g\rVert^{2}` | The same structure has `opening_pos : 0 < 2 * F * g 0 + ‖g‖ ^ 2`, line 15712. |

`tests/test_acceptance.py::_reviewed_navier_field` accepts only those complete
strings at those exact declaration, field and property paths, after checking
the pinned source digest and both authored lines. On `opening_pos`, the
current export may additionally insert `\allowbreak\;` immediately after its
two unchanged `\cdot` tokens; the complete remainder must still match the
source-corrected string. A changed sign, operand, `g` index or operator fails.
The distinct Lean-type pretty form of
`GenericTupleRealization.exists_realization` differs only by
`∑ i ∈ Finset.univ,` versus `∑ i,`; its authored source says
`∑ i : Fin 3,` and its exact kernel certificate is recorded below.

The preceding export checkpoint's `legacy-visible-text` gate passed all 873
ordered declarations. The current refreshed export still has all **873 frozen
logical-presentation hashes exact**, but its visible gate remains red until
the source-pinned kernel certificate is regenerated for the current JSON and
checker source. Apart from that one exact Lean type pair, its 30 changed
root/field strings are all either previously source-reviewed corrections or
the exact physical product breaks described below. The old whole-entry wire hashes remain
873/873 different because the new contract adds typed transport structure;
that diagnostic cannot override a visible or formal failure.

The 18 marker paths are approved only through
`_reviewed_navier_typed_field`: it checks the pinned copied-source digest,
declaration/field identity and exact old-to-new string transformation, or an
exact old/new whole-string SHA pair where several type markers combine.

| Named declaration and fields | Exact authorized change | Copied-source fact |
| --- | --- | --- |
| `ClosedIntervalMomentRepair.Data.hB`, `.hA`, `.hd` at both occurrences of `Data` | One `[-1,1]` display gains the typed `-1 : ℝ` endpoint. | `interval_pos : (-1 : ℝ) < 1` and `tex_expand I`, source lines 7102–7106. |
| `GlobalSlowProfiles.Regular.smooth` | One `ℝ × S` display marks the universe as `Set ℝ`. | `region := (univ : Set ℝ) ×ˢ S`, lines 9393–9402. |
| `GenericTupleRealization.Result.tends`, `.smooth_velocity`; `MixedDiagonalSchedule.ThreeSmoothSums.potential`, `.direct`, `.pressure` | One `a(j)` in each field becomes `{a(j)}_{(ℝ)}`. | Each corresponding source field writes `(a j : ℝ)`, lines 10507 and 34862–34866. |
| `ReferenceUniformStocks.Choice.δ_lt`, `NominalProfile.Controls.referenceWidth_small` | One `41/40` fraction in each field gains a grouped `ℝ` type marker; the current export also adds one product break hint after unchanged `2 \cdot`. | `rampLimit := Real.log (41 / 40 : ℝ)`, line 5282. |
| `PaperModulation.NominalHypotheses.h_range` | The interval's single zero endpoint gains a grouped `ℝ` type marker. | `h_range : h ∈ Ioo (0 : ℝ) (1 / 100)`, line 38917. |
| `BasePhaseGeometry.LargeBand.carrier` | One complete old/new TeX SHA pair, pinned in the checker. | `carrier : … (ChartScales.carrier h n : ℝ)` and `carrierFrequency` uses `1 / 2 : ℝ`, line 15786 and its definition. |
| `PaperModulation.Construction.A_smooth`, `.B_smooth` | One complete old/new TeX SHA pair per field, pinned in the checker. | Their domain contains `Ici (0 : ℝ)` and `(univ : Set ℝ)`, lines 38984–38985. |

For each simple replacement the checker requires exactly one old occurrence
and exact equality of the entire new TeX after that replacement. The source
span must contain the specified authored field. The two `rampLimit` fields
may also use the same exact product-break scanner, after the typed-marker
replacement. These approvals do not strip other typed markers or normalize
unrelated math.

The `navier-kernel-type-equivalence` release gate uses an independently
generated certificate at `output/acceptance/fidelity-navier-type.json`. The
checker elaborates the historical and fresh exact type strings, then asks the
Lean kernel to establish both `compiled theorem = fresh type` and
`fresh type = historical type`; a deliberately false equality must be rejected. Acceptance
pins the declaration/index and both complete string digests, rehashes the
historical and current JSON files and the compiled Navier `.olean`, and checks
the checker and kernel-helper source hashes, the exact ordered parse-repair
inventory and the two named kernel results. The preceding fresh-source
certificate **passed**
at `output/acceptance/fidelity-navier-type.json` (report SHA-256
`384eaecaa39dcdff29c7093ef7826ae059dc04b75bf23350afc10118c4e01337`),
against compiled `.olean` SHA-256
`f0073c5fecf8a3e1311a571897a78d26313c18eccff2ce83a7fb28ea5555c80b`.
The checker repaired only three source-backed pretty-parser spellings in
**both** pinned strings before elaboration: six `↑⊤` top coercions to `∞`,
one `↑k` to `(k : ℝ)`, and two `↑(a j)` to `(a j : ℝ)`.
The raw old and new SHA-256 values remain separately pinned; the Lean kernel
proved the compiled theorem has the fresh type and the fresh type equals the
historical type, while rejecting a false control.
The source-hash fields were added to the certificate contract after that run;
acceptance requires a regenerated final certificate before this gate passes
again.

The final fresh-source `NaturalProfile.ProfileFamily.mixed_error` fallback now
retains both authored `d.coefficients.epsilon_pos` proof arguments. The
`navier-mixed-error-fallback` gate passes on the full export: its source span,
shared fallback and `fallbackSources` each preserve those arguments, and its
TeX contains no `\char8943{}` elision. It does not treat every literal ellipsis
in an arbitrary Lean source as a defect.

`LinearWaveBounds.WaveCoefficients.corrected` is a separate source-backed
display check because the frozen compact snapshot contains no definition-body
TeX for this declaration. The copied source defines `addAmplitude` by the
lambda `fun n x => a.amplitude n x + f n x`, and `corrected` applies it to
`(a.withCutoff ψ).curlCorrection s d` (lines 22361–22364, 22396–22399).
The `navier-corrected-lambda` gate checks the exact declaration source span,
requires a nonempty formula RHS containing the displayed `(n,x) \mapsto`
amplitude addition and curl correction, and requires fragment references to
`withCutoff`, `amplitude` and `curlCorrection`. It also requires the same
complete RHS in each actual TeX and HTML renderer trace at this declaration.
A blank lambda, changed plus sign, lost source link or missing consumer event
fails. Browser layout and PDF geometry retain separate visual checks.

The three complete fallback replacements are also pinned by exact old/new
whole-string hashes and matching source spans: `FiniteResidual.Decomposition.pressure_reconstruction`
preserves the equation around `ActualPrimary.commonGauge` (source lines
33187–33188); `ActualCycleCoherence.Coherent.labels` presents the complete
`activeLabels standardRegion B N0` RHS (line 29404); and
`NaturalProfile.ProfileFamily.mixed_error` retains both authored
`d.coefficients.epsilon_pos` arguments (lines 4293–4301). The typed-base
grouping is limited to `PaperLocalization.Cutoffs.origin_mem`: source
`(0 : Space) ∈ U` (line 35218) and exact TeX
`0_{(ℝ³)} ∈ U` → `{0}_{(ℝ³)} ∈ U`. The fallback checker rejects ellipsis,
unsupported placeholders and any string drift. Native PDF and HTML generation
for this target still require separate successful runs.
