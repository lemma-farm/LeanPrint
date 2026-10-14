# Navier–Stokes legacy presentation review

The frozen source is `tests/corpus/projects/analysisdefs/AnalysisDefsTargets/NavierStokes.lean`
(SHA-256 `fcec3e4b832751455f3275c8afe1d9f74fee16db181818fd8d57f47b1ccfb5ca`).
The independent compact snapshot records all 873 ordered declarations, 937
fields, exact Lean types and captured root/field TeX. The current old logical
presentation hashes match **873/873**; whole-entry JSON hashes differ because
the new export carries typed transport metadata. The latter remain a reported
diagnostic, not a mathematical parity assertion.

Two field TeX differences are reviewed source corrections, with exact
old/new strings and a code-enforced source assertion:

| Declaration.field | Frozen TeX → current TeX | Copied-source evidence |
| --- | --- | --- |
| `PrimaryRepresentatives.ReferenceCone.theta_neg` | `g_{x} < 0` → `g_{0} < 0` | `structure ReferenceCone … (g : Plane)` has `theta_neg : g 0 < 0`, lines 15707–15711. |
| `PrimaryRepresentatives.ReferenceCone.opening_pos` | `0 < 2 \cdot F \cdot g_{x} + \lVert g\rVert^{2}` → `0 < 2 \cdot F \cdot g_{0} + \lVert g\rVert^{2}` | The same structure has `opening_pos : 0 < 2 * F * g 0 + ‖g‖ ^ 2`, line 15712. |

`tests/test_acceptance.py::_reviewed_navier_field` accepts only those complete
strings at those exact declaration, field and property paths, after checking
the pinned source digest and both authored lines. A one-character drift remains
a failure. All other visible differences stay red pending fresh export review:
typed markers around source-explicit numerals, intervals, `Set.univ` and real
coercions; changed fallbacks for unsupported constants; and one Lean-type
pretty form. The type of `GenericTupleRealization.exists_realization` differs
only by `∑ i ∈ Finset.univ,` versus `∑ i,`; its authored source says
`∑ i : Fin 3,`. It needs a separately recorded kernel equivalence result
before any exact whole-type exception is approved.

One actual loss remains a release failure: the `NaturalProfile.ProfileFamily`
field `mixed_error` uses two `⋯` proof argument elisions in `leanSource` and
`fallbackSources`, printed as `\char8943{}` in TeX. The exact authored field
contains `d.coefficients.epsilon_pos` twice. The
`navier-mixed-error-fallback` gate requires both arguments in the shared
fallback and no ellipsis; it is deliberately scoped to this proven case and
does not infer that every literal ellipsis in a Lean source is a defect.
