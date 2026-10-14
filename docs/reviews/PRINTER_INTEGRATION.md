# Structured printer integration review

**Verified:** the complete actual-source fixture passes **58 assertions across
22 visible formulas and 14 selected declarations**. Coverage accounts for 11
mathematical declarations and 3 declarations containing generated Lean fallback;
none are omitted or unavailable.

Reviewer: `/root/printer_structure`, independently inspecting the compiler and
profile integration after implementing the vendor printer API. This is not an
independent review of the vendor API itself. Review date: 14 October 2026.

## Scope and method

The review follows actual Lean source through declaration selection, expression
printing, the compatibility boundary, and canonical `Core` plan output. It
inspects visible `displayBody`, context rows, and record fields, rather than
counting duplicated raw evidence as separate rendered occurrences.

The source fixture is `tests/printer_structure/Integration.lean`; its independent
expectations are in `tests/printer_structure/verify_integration.py`. The final
source was rerun against the coordinated compiled checkpoint, without modifying
shared dependency outputs. The resulting artifact and machine-readable checks
are:

- `output/acceptance/printer-integration-plan.json`
- `output/acceptance/printer-integration-results.json`

These expectations are specified from source, not snapshots of whatever the
implementation emits.

## Verified behavior

- Constants intentionally printed as `x` retain distinct actual declaration
  identities and targets.
- A binder introduction and its repeated uses share the actual `FVarId`; two
  shadowed local scopes retain distinct identities.
- Literal ownership boundaries prevent the enclosing equality operator's
  navigation target from being assigned to literal `0`.
- Product and nested product patterns retain the same component targets in
  their displayed binders and bodies, and introduce those component identities
  into the canonical scope.
- Declaration-local parameter spelling changes `x` to `u` without changing its
  binding identity, including the original same-list `[tex ..., tex_name ...]`
  attribute order.
- Declarations selected before and after actual expression/application printer
  registrations retain their selected environments: earlier output is `q` /
  `F(0)`, later output is `r` / `G(0)`. Changed typography preserves the actual
  constant target in both cases. All selections are exported after the later
  rules have been registered.
- Generated Lean fallback survives ordinary formulas, grouped comparisons, and
  binder displays as typed evidence. Its compositional spelling is escaped
  `LeanCode`, and the required macro travels with each declaration.
- Every checked nonempty visible fragment tree reconstructs its formula's exact
  terminal TeX. Coverage counts grouped and binder fallback correctly.

This closes the previously unverified **expression extraction to canonical
navigation-fragment** path for these independently specified cases. The test
uses actual elaborated source and fresh local identities; it does not inject
hand-constructed reference IDs.

## Repairs exercised by the unchanged regression cases

The first full run failed on inferred pair patterns. The compiler exported the
receiver `p` while displayed components and the body referred to fresh `x`/`y`
identities absent from scope. The compiler now records recursive component
sources with a visited-identity guard, and validation includes both receiver and
explicit component introductions. A nested triple pattern verifies the
recursive case; removing body references was not used to conceal the failure.

The first same-list attribute test also failed: selection capture preceded its
own declaration's name annotation. Moving selection capture to after compilation
restored the original annotation order without letting later commands alter
previous selections. The final fixture keeps that original order.

Unknown profile constants initially used an untyped unsupported marker. They
now delegate to the generic typed fallback, and grouped/binder composition keeps
that fallback evidence through canonical planning. The final fixture retains
all three distinct fallback cases.

## Static profile and contract review

The mathematical and project profile packages no longer use `.latex` to compose
operands. Their remaining `.plain` uses check empty output, layout length,
delimiter presence, familiar coordinate labels, or display-name collision; the
output branch retains the original typed operand. Binder callbacks and pattern
renderers return `Tex`; an environment-local typed presentation registry keeps
pattern component references intact through local aliases.

Repeated references to one binder or constant intentionally share a navigation
target. A unique target for every printed glyph is not required. Vendor
annotation creation counters and plan node paths are distinct from semantic
target identity. Structural group boundaries prevent inheritance of a parent
operator's target by unlinked nested expressions.

Host navigation receives semantic identity, including `bindingId`, and chooses
its own destinations, activation and preview behavior. Exported plans do not
invent URLs or exact source spans for locals. Generated Lean text is generated
provenance; independently captured author source remains separate.

The final vendor-only checkpoint also passes
`tests/printer_structure/Structure.lean`, including Unicode and TeX metacharacter
escaping, structural name-ID collision cases, and dispatcher erasure/order
checks. The legacy whole-expression fallback option uses typed `isFallback`,
not marker-string detection.

## Limits

This review does not claim browser event routing, live runtime context handles,
or source-preview resolution from the structural tests. Those require the
separate browser/runtime checks. It also does not establish that every custom
third-party printer preserves its operand structure: custom printers must use
the compositional API rather than terminal string projections.

## Real-source profile and structure selection timing

The Heat target's imported owner module selected its declarations before loading
the mathematical profile. Importing `Math` in its later document wrapper did not
change those immutable selections. A temporary source-only wrapper explicitly
reselected the Gaussian kernel and heat-equation proposition after importing
`Math`; assertions restored `\mathbb R`, `\text{a proposition}`, and
`K_{\alpha}(x,t)`. This probe used existing dependency artifacts and deleted its
temporary source/output. A migration must load the intended profile before the
original selection, or deliberately select again in a document context.

The CKN expressions source selects `NSEData` at its structure declaration and
adds `tex_name "D_xu"` to its projection in a later command. The original
selection therefore retains `\mathit{Dxu}` in both the schema and its dependent
weak-derivative field. Later selected declarations do retain `D_xu`, including
`SatisfiesLocalEnergyInequality` and the inherited components of
`LocalWeakNSESolution`. This is a selection-timing difference from the former
final-environment behavior, not a failure to preserve the field annotation.

`tests/printer_structure/FieldSelection.lean` and
`verify_field_selection.py` independently check **9 assertions over 4
selections**: an earlier selection remains unchanged, a later child sees the
annotated inherited component, an owner selected after its projection annotation
uses that annotation in both its schema and dependent field, and an explicit
reselection sees the later annotation. The probe passed against the coordinated
compiled checkpoint. Lean rejects attributes directly on structure fields;
the source-level alternative is to declare the structure, annotate its
projection, then apply `attribute [tex "title"] Owner`. No replay-time enrichment
with the final environment is needed.

The CKN parent display change from `toNSEData` to `(u,D_xu,p,f)` is a separate
compiler choice: inherited component normalization explicitly constructs the
tuple in `Export.declaration`. It is not caused by snapshot timing. Its acceptance
against the frozen presentation policy belongs to the corpus migration review.
