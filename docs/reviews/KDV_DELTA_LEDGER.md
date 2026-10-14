# KdV target presentation review

The frozen `AnalysisDefsTargets/KdV.lean` source has SHA-256
`dcc4320a74021b48c3b5ac358f57979353dda3ea0ca8c7ef53a66c7f72759619`.
The final nine-declaration export passes the frozen ordered visible comparator
with eight narrowly reviewed string changes and zero unreviewed differences.
The old JSON wire hashes remain a separate diagnostic because the new plan
contains typed navigation and source evidence.

Four `HasH1Regularity` field bindings group the same unpacked `u` and `Dₓu`
components as the source's `unpack data as ⟨u, Dₓu, _⟩`. The
`nonDispersiveSchwartzSolutionsAreMultiSolitons` type moves only its authored
almost-everywhere initial-trace binder before the equality. These are exact
named transformations checked against the pinned source and complete old/new
strings.

The remaining three changes are `H1Solution.toKdVData.bindingTex` and
`H1Solution.regularity.{bindingTex,typeTex}`. Source line 81 explicitly assigns
`attribute [tex_name r"\mathit{data}"] H1Solution.toKdVData`; each of those
three strings replaces exactly one old `(u,D_xu)` receiver with
`\mathit{data}` and otherwise matches byte for byte. The actual v2 plan must
also pass `parent-projection-alias`: the rendered regularity body uses the
authored alias, while its inherited parent retains the `(u,D_xu)` component
tuple and all three field identities. The comparator does not approve this
raw bridge correction if the plan is absent or fails that gate.

The A12 kernel fidelity report separately records the four changed historical
KdV APIs and limits its equivalence claim; the visible comparator makes no
claim that those APIs are definitionally unchanged.
