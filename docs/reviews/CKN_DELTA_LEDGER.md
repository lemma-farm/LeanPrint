# CKN pretty-export parity ledger

This review compares the fresh `ckn-expressions` legacy export with the frozen
original JSON, using the exact copied [CKN source](../../tests/corpus/analysisdefs/examples/CKN.lean)
(SHA-256 `7304e00dde52607b7566d9500237c29f584efb8042b45be0c543590f40736825`)
and [original export](../../tests/corpus/golden/analysisdefs/output/pdf/ckn-expressions.json)
(SHA-256 `76eb282043cd619e01cfba5e15f9a7e21db7f3a4f2884e61a1e3ae2443a505c7`).
These are captured inputs, not renderer-generated expectations. The named rows
below record the initial **pending review or repair** state. The independent
review at the end approves three exact body pairs only; no row is a blanket
parity waiver.

| Declaration / surface | Observed old → new | Source evidence | Proposed disposition |
| --- | --- | --- | --- |
| `testFunctions` root type | “normed ℝ-vector space” → “normed vector space over ℝ”; extra parentheses and instance braces | `[NormedSpace ℝ X]`, `[NormedSpace ℝ Y]`, lines 62–67 | Same Lean type, different selected notation. Review typography and capture order; no mathematical exception needed if the old phrase is restored. |
| `HasWeakDerivativeOn` root type; `integral_eq` field | Inner-product/normed-space phrase and instance braces change; `y'` acquires braces in its binder and uses | Lines 107–121 | Presentation-rule/binder spelling regression candidate. Keep the exact root and field TeX gate red until repaired or explicitly approved with a scoped expected value. |
| `NSEData.Dxu` field and later `data.Dxu` uses | Initial export lost authored `D_xu`; the fresh source overlay restores the field exactly and later projections now use `{D_xu}` where old TeX used ungrouped `D_xu` | The source adds `attribute [tex_name "D_xu"] NSEData.Dxu` **after** the structure, line 147; uses at lines 171, 189, 284, 308, 318 | **Name defect repaired in fresh export; grouping delta pending.** The migration moves only selection timing, preserving immutable declaration-time capture. Compare grouped TeX under actual PDF/HTML output; do not normalize `Dxu` and `D_xu` as strings. |
| `NSEData.weakDerivative` field | Compact `… for a.e. t ∈ I` becomes `For almost every t ∈ I, […]` | Source uses `∀ᵐ t ∂volume.restrict I`, lines 143–145 | Equivalent quantifier only if measure restriction and body remain intact. Review as a named layout/wording delta; preserve source-bound `t` identity. |
| `HasEnergyRegularityOn` root type; `SolvesDistributionalNSE` and `SatisfiesLocalEnergyInequality` root types; `LocalWeakNSESolution.toNSEData` field | `Data(Ω, I)` gains `\allowbreak` after the comma | Source applications at lines 162, 180, 196, 209 | Line-break hint only. A narrowly scoped TeX comparison may ignore this control sequence after PDF width and ordered argument checks; the raw old-wire hash remains diagnostic. |
| `HasEnergyRegularityOn.velocityTimeBound` field | `∞` becomes `∞_{([0,∞])}` | Source `essSup … < ∞` has **no explicit annotation** on the infinity, lines 165–168 | **FB-06 defect candidate.** The inferred result type alone must not trigger an explicit type marker. Require paired explicit/inferred source tests; do not strip typed markers or approve this field delta without a source fact. |
| `LocalWeakNSESolution.toNSEData`, `energyRegularity`, `equations`, `energyInequality` fields | The inherited projection `toNSEData` becomes expanded `(u,D_xu,p,f)`; the projection’s binding caption also changes | Source `extends NSEData Ω I` and three uses of `toNSEData`, lines 207–217 | **Approved exact FB-08 structural view, after the independent 50-assertion audit below.** The complete inherited record and original receiver remain in the canonical evidence; the tuple is only its four-data-component display. |
| `epsilonRegularityL3` root type | `\lvert u\rvert^3`, `\lvert p\rvert^{3/2}`, `\lvert f\rvert^q` become norm forms with explicit real exponent subscripts; `Q_{(1/2)}` becomes `Q_{1/2}` | Source uses `‖u z‖ₑ ^ (3 : ℝ)`, `‖p z‖ₑ ^ (3 / 2 : ℝ)`, `‖f z‖ₑ ^ (q : ℝ)`, `Q (1 / 2)`, lines 280–292 | Norm and exponent typing can be more faithful to source, but require independently authored expected math plus a check that the source type marker is present only when explicit. The radius and restored Dxu grouping need separate visual review. |
| `epsilonRegularityGradient` root type | `\limsup_{r\downarrow 0}` becomes `\limsup_{r\to 0^{+}_{(ℝ)}}`; implication delimiters differ | Source `limsup … (𝓝[>] (0 : ℝ))`, lines 305–313 | Right-sided limit is source-backed; explicit `ℝ` marker is a proposed FB-06 delta. Verify direction and binder dependency with a dedicated expected expression. Restored Dxu grouping is a separate typography delta. |
| `caffarelliKohnNirenberg` root type | Only TeX grouping around the restored `{D_xu}` projection differs in captured root TeX | Source theorem lines 316–322 and late attribute line 147 | Name identity is restored. Review grouping as a named presentation delta; no theorem-wide exception. |

The other seven declarations—`IsCompactlyContained`,
`parabolicHausdorffMeasure`, `Q`, `aeHolderNormOn`,
`IsHolderRegularPoint`, `singularSet`, and `betaSq`—have exactly the frozen
root and field TeX but different full JSON hashes. This **does not** imply
their definition bodies agree: the frozen full pretty export contains nine
`definition.body.tex` strings which the compact root/field snapshot omitted.
Only `IsCompactlyContained`, `Q`, and `IsHolderRegularPoint` match byte for
byte. The six changes below are separately gated by
`frozen-definition-bodies`; each digest is SHA-256 of the exact UTF-8 TeX
string, truncated here to 16 hex digits for review. The test uses the full
pinned strings, not these abbreviated digests.

| Declaration, source line | Old body digest → new body digest | Visible change requiring review |
| --- | --- | --- |
| `testFunctions`, 62 | `9464ba45d98937c4` → `5bd09d8bf2b48fa9` | Comprehension formatting and an expanded explicit smoothness exponent; check the bounded-support and smoothness conjuncts. |
| `SatisfiesLocalEnergyInequality`, 195 | `44dd91c02aa5bc78` → `50a81d70bc5b3639` | Small TeX change within a long inequality; compare terms and quantifier order exactly. |
| `parabolicHausdorffMeasure`, 235 | `dec0c47cbda2c604` → `c504420891fad863` | Product/metric expression grows substantially; check snowflake exponent, measure and arguments. |
| `aeHolderNormOn`, 249 | `5526549d23d4758b` → `cc630ebba181f1c4` | Nested infimum becomes aligned prose; check both binders and almost-everywhere restriction. |
| `singularSet`, 269 | `eb4f5df7bda78135` → `74dc03631d829f7d` | Comprehension becomes aligned; check the spatial cylinder and regularity predicate. |
| `betaSq`, 293 | `5ee3816f366eed81` → `5f36c9f95238a19e` | `max(r,0)^{-1}` prints as `r_+^{-1}` and another `max` changes; check the source-authored positive-part interpretation. |

The new export adds contract data such as identity, source and top-level
logical presentation; all 17 CKN entries have a new top-level logical tree
absent from the old wire shape. Those whole-entry hashes are **diagnostic
only**. The release gate instead requires exact captured root, field and body
text, exact formal declaration inventory, verified source spans, preserved old
logical hashes when present, and agreement of independently consumed renderer
traces. The independent review below approves three exact changed body pairs. All
remaining changes stay gated until their separately stated conditions pass.

The implemented source migration for the late `D_xu` annotation is a hash-pinned generated
source overlay under `.local/migration-source/examples/CKN.lean`. It moves only
the `NSEData` presentation selection to after the existing projection-name
attribute. The original mathematical declarations remain frozen; the sidecar
maps unchanged UTF-8 bytes back to the copied source and identifies the moved
selection as generated migration text. The authoritative fresh corpus export
shows the authored field name again. Its plan has 102 exact verified overlay
spans, six touching named edit bytes; the remaining grouped projection TeX is
still a separate review item.

The CKN reference mode has a separate literal-source check. Its fresh source
slice for `NSEData` loses only the moved `tex "Navier–Stokes data", ` selection
prefix; the other 30 source slices and all “Written as” previews match the
frozen reference JSON exactly. The insertion shifts the `line`/`endLine`
numbers of the following 19 entries by one. The check requires those exact
changes and no others, while the plan's 558 spans independently verify the
generated source bytes (18 touch named edits).

The automated gate is `python3 -m unittest tests.test_acceptance` and the
fresh-artifact audit is `python3 scripts/validate.py --full`. The latter must
stay incomplete while any unreviewed named text or captured body delta remains. The
comparator checks every frozen root/field TeX string in order,
reports the changed field names, and keeps old full-wire hashes as a separate
diagnostic. Its expression transport adapter removes only list-valued
`references` and fallback-free `fragments` from TeX-bearing nodes under
formula/binder schema branches; it does not erase typed notation, authored
macros, fallback source, `Dxu`, or logical layout.


## Independent source-backed delta decisions

Reviewer: `/root/printer_structure`, 14 October 2026. This review read the frozen
full export, the current full export, and the copied mathematical source. It ran
no Lean builds and changed no production printer. The three approvals below are
limited to the named `definition.body.tex` surface and the exact old/new SHA-256
pair. They do not approve declaration roots, other fields, or later output drift.

### Approved exact body pairs

1. **`SatisfiesLocalEnergyInequality`, source lines 195–202.** The source uses
   `‖u z‖ ^ 2` twice, so double norm bars express its vector norm more explicitly
   than the former single absolute-value bars. The authored projection symbol
   `D_xu` is grouped before the receiver subscript, avoiding two subscripts on
   the same TeX atom. There are exactly two occurrences of each replacement:
   `D_xu_{` → `{D_xu}_{`, and
   `\lvert u_{\mathit{data}}(z)\rvert` →
   `\lVert u_{\mathit{data}}(z)\rVert`.
   Applying precisely those replacements to the frozen body produces the entire
   current body byte for byte. Quantifiers, nonnegativity condition, integral
   domain, coefficients, derivatives, pressure, force, and multiplication by
   the test function are unchanged.
2. **`singularSet`, source lines 269–271.** The aligned comprehension retains
   the ambient space `ℝ³ × ℝ`, one binder `z`, and exactly the two ordered
   conjuncts `z ∈ Ω × I` and `¬Regular(u;z)`. Changing the binder separator from
   colon to membership and breaking the conjunction into aligned lines is a
   presentation change. No domain or negation has been removed.
3. **`betaSq`, source lines 294–297.** Both positive-part symbols correspond to
   actual `ENNReal.ofReal` calls: the radius and the Hilbert–Schmidt inner
   product. In this formula `a_+` means `max(a,0)`, embedded in the nonnegative
   extended reals. The first factor is the inverse of that positive part, not
   the positive part of a real inverse. Its TeX attaches subscript `+` and
   superscript `-1` to the same radius base. The cylinder `Q_r(z_0)`, inner
   product arguments, integral, and differential remain exact. In particular,
   this does not replace the first factor by the unrestricted real `r⁻¹`.

#### `SatisfiesLocalEnergyInequality` exact evidence

Old SHA-256: `44dd91c02aa5bc78e2d23e206b4f674baffe52e489211d33a42f47e66d691c62`

```tex
\forall \psi : \ensuremath{\mathbb R^3} \times \mathbb R \to \mathbb R,\ \psi \in C^\infty_c((\Omega\times I);\mathbb R) \implies \left((\forall z : \ensuremath{\mathbb R^3} \times \mathbb R,\ 0 \leq \psi(z)) \implies 2 \cdot \int_{\Omega\times I} \ensuremath{\langle D_xu_{\mathit{data}}(z), D_xu_{\mathit{data}}(z)\rangle_{\mathrm{HS}}} \cdot \psi(z)\,\mathrm dz \leq \int_{\Omega\times I} \bigl[\lvert u_{\mathit{data}}(z)\rvert^{2} \cdot (\ensuremath{\partial_t \psi (z)} + \ensuremath{\Delta_x \psi (z)}) + (\lvert u_{\mathit{data}}(z)\rvert^{2} + 2 \cdot p_{\mathit{data}}(z)) \cdot (u_{\mathit{data}}(z)\cdot \ensuremath{\nabla_x \psi (z)}) + 2 \cdot (f_{\mathit{data}}(z)\cdot u_{\mathit{data}}(z)) \cdot \psi(z)\bigr]\,\mathrm dz\right)
```

Approved new SHA-256: `50a81d70bc5b363990f84f7e9d17abbacb3df5aba86a56d98027b0a57a307f2c`

```tex
\forall \psi : \ensuremath{\mathbb R^3} \times \mathbb R \to \mathbb R,\ \psi \in C^\infty_c((\Omega\times I);\mathbb R) \implies \left((\forall z : \ensuremath{\mathbb R^3} \times \mathbb R,\ 0 \leq \psi(z)) \implies 2 \cdot \int_{\Omega\times I} \ensuremath{\langle {D_xu}_{\mathit{data}}(z), {D_xu}_{\mathit{data}}(z)\rangle_{\mathrm{HS}}} \cdot \psi(z)\,\mathrm dz \leq \int_{\Omega\times I} \bigl[\lVert u_{\mathit{data}}(z)\rVert^{2} \cdot (\ensuremath{\partial_t \psi (z)} + \ensuremath{\Delta_x \psi (z)}) + (\lVert u_{\mathit{data}}(z)\rVert^{2} + 2 \cdot p_{\mathit{data}}(z)) \cdot (u_{\mathit{data}}(z)\cdot \ensuremath{\nabla_x \psi (z)}) + 2 \cdot (f_{\mathit{data}}(z)\cdot u_{\mathit{data}}(z)) \cdot \psi(z)\bigr]\,\mathrm dz\right)
```

#### `singularSet` exact evidence

Old SHA-256: `eb4f5df7bda7813512c2d9a936026e4c920c41a0ca7058fb7543789fbab8f2b8`

```tex
\bigl\{z:\ensuremath{\mathbb R^3} \times \mathbb R\mid z \in \Omega\times I \wedge \mathop{\neg} \mathsf{Regular}(u;z)\bigr\}
```

Approved new SHA-256: `74dc03631d829f7dc271e2ff875e3d452f961d0ce8550daaaec896d6ab421561`

```tex
\left\{z\in \ensuremath{\mathbb R^3} \times \mathbb R\;\middle|\;\begin{aligned}&z \in \Omega\times I\\&{}\land \mathop{\neg} \mathsf{Regular}(u;z)\end{aligned}\right\}
```

#### `betaSq` exact evidence

Old SHA-256: `5ee3816f366eed81ebfa8867d2a3896146b3c3138cac55deef6180dfe46e36f4`

```tex
(\max(r,0))^{-1} \cdot \int_{Q_{r}(z_0)} \max(\ensuremath{\langle D_{x}u(z), D_{x}u(z)\rangle_{\mathrm{HS}}},0)\,\mathrm dz
```

Approved new SHA-256: `5f36c9f95238a19e878c5bad93025cacc0d2e5df167f8c1ce07d2acbfd01b891`

```tex
(r)^{-1}_{+} \cdot \int_{Q_{r}(z_0)} (\ensuremath{\langle D_{x}u(z), D_{x}u(z)\rangle_{\mathrm{HS}}})_{+}\,\mathrm dz
```

### Remaining changes: required narrow expectations

- **`testFunctions` body:** the source explicitly writes `(⊤ : ℕ∞)`. Its type
  indication is therefore an intended FB-06 change, unlike an annotation on an
  inferred infinity. A final expectation must retain exactly one function binder
  `φ : X → Y`, `ContDiff ℝ ⊤ φ`, compact support, and `tsupport φ ⊆ Ω`, in that
  order. The reviewed current segment is
  `C^{\infty_{(\mathbb N\cup\{\infty\})}}_{\mathbb R}`; grouping the
  complete infinity before its type marker is permitted only in this explicitly
  annotated position. The aligned conjunction does not justify dropping either
  compact support or support containment. Keep the full-body gate red until the
  final grouped output has its own exact expected string.
- **`parabolicHausdorffMeasure` body:** source lines 235–239 explicitly annotate
  the snowflaking homeomorphism as `Rpar ≃ₜ ℝ` and the measure as
  `Measure (ℝ³ × Rpar)`; `Rpar` itself explicitly uses exponent `(1 / 2 : ℝ)`.
  These three type indications are source-backed. The product map must still
  have identity on `ℝ³` first and the snowflaking map from `Rpar` to `ℝ` second;
  its pushforward must apply to `H^d` on `ℝ³ × Rpar`. Current segments
  `...}_{(\operatorname{Homeomorph}(...))}` and
  `\mathcal H^d_{...}_{(\operatorname{Measures}(...))}` attach another
  subscript to an already scripted atom. Keep this body red until grouping
  repairs the whole base and actual TeX consumers accept it. Type verbosity is
  not a reason to discard the map direction, product factor, or measure domain.
- **`aeHolderNormOn` body:** source lines 250–255 take an infimum over
  `w : X → Y`, restricted by `w =ᵐ[volume.restrict U] g`, of the sum of a
  supremum over `x : U` and the Hölder seminorm. The aligned infimum is acceptable
  only if those two dependencies survive. Replacing
  `w=g\text{ a.e. on }U;\mu_X` with
  `w=g\text{ eventually along }\LeanCode{ae (volume.restrict U)}` preserves
  honest Lean evidence but degrades the previously available mathematical
  presentation. **Keep red.** The repaired expectation must explicitly say
  almost everywhere with restricted volume on `U`, preserve the bound `w` in
  both summands, and keep the subtype supremum over `U`. Neither unconstrained
  `inf w` nor a supremum over the whole `X` is acceptable.
- **`HasEnergyRegularityOn.velocityTimeBound`:** line 166–167 contains inferred
  `∞`, not `(∞ : ℝ≥0∞)`. The artifact inspected in this independent review now
  matches the old field TeX exactly; the earlier synthetic infinity marker is
  not approved. Preserve the essential supremum over time restricted to `J`,
  the spatial `L²` norm with volume restricted to `U`, and unannotated infinity.
- **`epsilonRegularityL3`:** lines 284–287 explicitly annotate exponent `3`,
  exponent `3/2`, and the coercion of `q` to real. FB-06 may retain exactly these
  real type indicators. The vector-valued `u` and `f` use norm bars; real-valued
  `p` may retain absolute-value bars. None may lose its exponent. The half-radius
  `Q_{1 / 2}` is the same scalar radius as `Q_{(\frac12)}`; no type marker is
  justified on that inferred radius merely by its expected type. Explicit
  destructuring of `sol.toNSEData` must continue to identify the same `u`,
  derivative, `p`, and `f` in the hypothesis and conclusion. Keep the whole root
  gate red pending the explicit-unpack repair and exact final typed grouping.
- **`epsilonRegularityGradient`:** lines 307–310 specify the right neighborhood
  filter `𝓝[>] (0 : ℝ)`. Both `r↓0` and `r→0⁺` express the source's direction;
  the real type indication comes from the explicit zero. The limit must stay
  right-sided and scoped to the radius of `β² Dₓu z₀`, with threshold `ε₁²` and
  conclusion `z₀ ∉ singularSet Ω I u` unchanged. Do not waive the whole theorem
  for this local difference.
- **Inherited `LocalWeakNSESolution` fields:** resolved by the independent
  full-parent audit below. The source `extends NSEData Ω I` supplies the
  constructor/field metadata required by FB-08; no source `let` is needed for
  this inherited-record structural view. The four-component tuple is not the
  full mathematical record: all four proof fields remain separately represented.
  The later theorems' explicit local destructuring is a different case and
  remains subject to its own tests.

Braces around `y'` and instance names preserve those exact binder spellings;
`\allowbreak` after the comma in `Data(Ω,I)` changes only legal break positions.
These can be checked as exact, named surface transformations. They do not allow
removing arbitrary braces or commands elsewhere. The phrases “normed ℝ-vector
space” and “normed vector space over ℝ” denote the same hypothesis; the new
“a inner product space” is a grammatical blemish, not a mathematical change.
No theorem-wide normalization or fresh-output snapshot is authorized by these
observations.


## Resolved inherited-record view: exact CKN field quartet

The independently authored receiver test
`tests/printer_structure/verify_ckn_inheritance.py` passes **50 assertions** on
the fresh contract-v2 plan. This resolves the earlier concern rather than
normalizing away its spelling. FB-08 allows an inherited structure view based
on actual constructor/field metadata when its dependencies and local scope
remain intact. The source at lines 207–217 declares exactly this inheritance.

The audit establishes all of the following:

- The canonical original constructor telescope retains `toNSEData`,
  `energyRegularity`, `equations`, and `energyInequality`, in order, with four
  distinct local binder identities. The display planner's parent section does
  not delete that original telescope.
- The parent is exactly `CKNChallenge.NSEData` applied to the original `Ω` and
  `I`, in order. All eight projection IDs remain: `isOpenSpace`, `isOpenTime`,
  `ordConnectedTime`, `u`, `Dxu`, `p`, `f`, and `weakDerivative`. Their proof flags
  are exactly `true,true,true,false,false,false,false,true`. Therefore the
  visible tuple's four entries do not stand in for omitted proof assumptions.
- The openness and order-convexity fields retain their exact parameter
  dependencies. In raw elaborated evidence for `weakDerivative`, both
  `NSEData.u` and `NSEData.Dxu` receive the original `Ω`, `I`, and receiver
  `FVarId`, before their space-time arguments. This establishes the actual
  parent-projection route, not an inference from printed `u` or `D_xu`.
- The child equations and energy-inequality predicates retain exactly the
  receiver and implicit `Ω,I` free dependencies. The energy-regularity condition
  also retains `q`. No inherited projection invents a component binder or a
  proof variable; the proof fields stay certified by the original receiver's
  type. The Core validator checks the original full field telescope before
  the inherited views.

The accepted transformation is limited to the four fields of
`CKNChallenge.LocalWeakNSESolution`, and to their `nameTex`, `bindingTex`, and
`type.tex` surfaces. Starting from each exact frozen string, replace only
`\mathit{toNSEData}` with `(u,D_xu,p,f)` and
`\mathsf{Data}(\Omega, I)` with
`\mathsf{Data}(\Omega,\allowbreak I)`. All remaining bytes must agree.
The test additionally requires exactly four old and new fields in the same
order. This is not a global permission to replace receiver names with tuples.
The parent components heading itself is a plain display formula; this review
claims identity preservation through the original receiver and projection
routes, not a new per-component clickable target in that heading.

Concrete old/new field type strings follow. The full field-caption and binder
checks remain in the independent test.

`toNSEData`:

Old:

```tex
\mathsf{Data}(\Omega, I)
```

Approved new:

```tex
\mathsf{Data}(\Omega,\allowbreak I)
```

`energyRegularity`:

Old:

```tex
\forall U : \mathcal P(\ensuremath{\mathbb R^3}),\ \forall J : \mathcal P(\mathbb R),\ U\text{ is open} \wedge \ensuremath{U \Subset \Omega} \wedge J\text{ is order-convex} \wedge \ensuremath{J \Subset I} \implies \mathsf{Energy}_{q}(\mathit{toNSEData};U\times J)
```

Approved new:

```tex
\forall U : \mathcal P(\ensuremath{\mathbb R^3}),\ \forall J : \mathcal P(\mathbb R),\ U\text{ is open} \wedge \ensuremath{U \Subset \Omega} \wedge J\text{ is order-convex} \wedge \ensuremath{J \Subset I} \implies \mathsf{Energy}_{q}((u,D_xu,p,f);U\times J)
```

`equations`:

Old:

```tex
\mathsf{NSE}_{\mathrm{dist}}(\mathit{toNSEData})
```

Approved new:

```tex
\mathsf{NSE}_{\mathrm{dist}}((u,D_xu,p,f))
```

`energyInequality`:

Old:

```tex
\mathsf{LEI}(\mathit{toNSEData})
```

Approved new:

```tex
\mathsf{LEI}((u,D_xu,p,f))
```


## Final restricted-a.e. and explicit-type body checkpoint

The final profile checkpoint resolves the three remaining body conditions above.
Each approval is still one exact old/new whole-body pair. The acceptance
`frozen-definition-bodies` gate now checks nine bodies: three unchanged and six
individually reviewed deltas. The separate `ckn-inheritance` release gate runs
the 50 structural assertions against the validator's explicit artifact paths.

- `testFunctions` retains all three ordered source conjuncts. Its one smoothness
  order annotation comes from `(⊤ : ℕ∞)`, and now groups the complete infinity
  before attaching that type marker.
- `parabolicHausdorffMeasure` retains the product map's order and direction and
  the Hausdorff measure domain. All three authored type locations are retained;
  grouped bases eliminate the former duplicate-subscript defect.
- `aeHolderNormOn` now restores the restricted almost-everywhere condition
  `w=g` on `U` with volume `μ_X`. The aligned infimum retains its function binder,
  subtype supremum over `U`, and Hölder seminorm sum. Its vector norm is displayed
  with double bars. The unsupported-filter fallback is gone.

### Final `testFunctions` body

Old SHA-256: `9464ba45d98937c4426b07d33115a4cd0cc5dbf123185bfcfb5adf4c9edf571b`

```tex
\bigl\{\varphi:X \to Y\mid \varphi\in C^{\infty}_{\mathbb R} \wedge \varphi\text{ has compact support} \wedge \operatorname{supp}(\varphi) \subseteq \Omega\bigr\}
```

Approved new SHA-256: `85ad06c5ec27e9480eab03cab7f3cb6d0c85340af5dcbfbf0e38e15c27586bb8`

```tex
\left\{\varphi : X \to Y\;\middle|\;\begin{aligned}&\varphi\in C^{{\infty}_{(\mathbb N\cup\{\infty\})}}_{\mathbb R}\\&{}\land \varphi\text{ has compact support}\\&{}\land \operatorname{supp}(\varphi) \subseteq \Omega\end{aligned}\right\}
```

### Final `parabolicHausdorffMeasure` body

Old SHA-256: `dec0c47cbda2c6043a00da68bd1c2286e728816e44fa4b91b5a5da1da7b1410e`

```tex
(\mathrm{id}_{\ensuremath{\mathbb R^3}}\times \mathrm{id}_{\mathbb R,\mathrm{snow}(\frac{1}{2})})_{*}\mathcal H^{d}_{\ensuremath{\mathbb R^3} \times \mathbb R_{\mathrm{snow},1/2}}
```

Approved new SHA-256: `6b05c2ab476f0302ee7e596453fb7ef88b6daf89cf79ecc5e9366275d4e83909`

```tex
(\mathrm{id}_{\ensuremath{\mathbb R^3}}\times {\mathrm{id}_{\mathbb R,\mathrm{snow}({\frac{1}{2}}_{(\mathbb R)})}}_{(\operatorname{Homeomorph}(\operatorname{Snowflake}_{{\frac{1}{2}}_{(\mathbb R)}}(\mathbb R),\allowbreak \mathbb R))})_{*}{\mathcal H^{d}_{\ensuremath{\mathbb R^3} \times \mathbb R_{\mathrm{snow},1/2}}}_{(\operatorname{Measures}(\ensuremath{\mathbb R^3} \times \mathbb R_{\mathrm{snow},1/2}))}
```

### Final `aeHolderNormOn` body

Old SHA-256: `5526549d23d4758b2dfebb0941b9da2d087af56710212fb52d961e83b8d52696`

```tex
\inf_{w\in X \to Y} \inf_{w=g\text{ a.e. on }U;\mu_{X}} \Bigl[\left(\sup_{x'\in U} \lvert w(x')\rvert\right) + [w]_{C^{\gamma}(U)}\Bigr]
```

Approved new SHA-256: `4abf033dbfdd710bff4b41d51276e10959e3098feb75a4c2c34a20e3b3bfa18b`

```tex
\begin{aligned}[t]&\inf\quad \bigl(\sup_{{x'}\in U} \lVert w({x'})\rVert\bigr) + [w]_{C^{\gamma}(U)}\\[5pt]&\text{over }w\in X \to Y\\[2pt]&\text{subject to }w=g\text{ a.e. on }U;\mu_{X}\end{aligned}
```
