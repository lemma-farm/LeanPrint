# Structured printer integration review

Reviewer: `/root/printer_structure`, independently inspecting the compiler and
profile integration after implementing the vendor printer API. This is not an
independent review of the vendor API itself. Review date: 14 October 2026.

## Scope and method

The review follows actual Lean source through declaration selection, expression
printing, the compatibility boundary, and canonical `Core` plan output. It
inspects visible `displayBody`, context rows, and record fields, rather than
counting duplicated raw evidence as separate rendered occurrences.

The fixture `tests/printer_structure/Integration.lean` covers constants sharing
`x` typography, repeated and shadowed local binders, literal ownership, inferred and nested
product patterns, a declaration-local parameter spelling, generated Lean
source fallback, unknown functions in a grouped comparison, and an unknown
binder type. These expectations are independently specified from source; they
are not snapshots of whatever the implementation emits.

## Static profile review

The mathematical and project profile packages no longer use `.latex` to compose
operands. Their remaining `.plain` uses check empty output, layout length,
delimiter presence, familiar coordinate labels, or display-name collision; the
output branch retains the original typed operand. These checks do not transport
semantic identity through typography.

Binder callbacks and pattern renderers now return `Tex`. The review identified
two places where pattern aliases were still stored as plain `View.tex` strings;
the compiler/profile owners introduced an environment-local typed presentation
registry so local pattern component references can survive reuse. Runtime
verification of the source fixture is required before treating that fix as
confirmed.

## Identity contract

Navigation target identity is shared by repeated references to one binder or
constant. A separate unique target for every printed glyph is not required by
the current consumer. Vendor annotation creation counters and plan node paths
are distinct from semantic target identity; this review does not request a new
public occurrence contract.

A literal or unlinked expression still needs an ownership boundary when it sits
inside a linked operator. The browser chooses the nearest reference marker, so
flattening that boundary would wrongly assign the enclosing operator's hover to
the literal. The compiler now emits structural group boundaries for these
cases. Host navigation must receive semantic identities, including `bindingId`,
and resolve destinations/context itself; exported plans do not invent URLs.

## Fallback contract

The review found that the unknown-constant profile branch emitted a plain
unsupported marker while the export did not enable the legacy option that
converted that marker to generated Lean. The profile owner replaced this with
explicit `Tex.fallback` evidence. The compiler/Core owners are preserving typed
fallback leaves through grouped expressions and binder displays; whole-formula
fallback alone is insufficient for these compositions.

Generated Lean text is generated provenance. It must not be relabeled as an
exact source span for a local variable or derived presentation. Exact source
provenance remains attached to independently captured author source.

## Executed verification

The actual full fixture elaborates, but canonical planning currently fails on
`PrinterIntegration.sumPair` with `Free presentation reference`. The raw
`output/acceptance/printer-integration-raw.json` shows why: the parameter list
introduces only the receiver `p`; its displayed `(x,y)` pattern and the body
`x + y` refer to two fresh component identities absent from the exported scope.
The typed local presentation now preserves the component targets correctly;
component **introductions** are the remaining missing piece at that tested
checkpoint. The compiler owner has since added recursive component-source
introductions with a visited-identity guard, and the Core owner updated scope
validation to include both the receiver and those explicit sources; the full
fixture rerun is pending the coordinated rebuild. Removing the body
references would conceal the error and is not an acceptable repair.

A second actual regression is attribute order in one declaration:
`@[tex "...", tex_name "R" names := (x := "u")]` captures presentation before
that same list's `tex_name` is applied. It renders `x = x`, whereas reversing the
attribute order renders the intended `u = u`. The full fixture retains the
original order so this remains a reproducible failing expectation.

A temporary source-only probe excluding the pair-pattern selection and reversing
the attribute order passed **40 assertions across 18 visible formulas**. It
verified distinct targets for constants both printed `x`, shared targets for
repeated local uses, two identities for shadowed binders, literal ownership
boundaries, renamed-binder identity, generated fallback in grouped comparisons
and binder displays, and exact fragment-to-TeX reconstruction. It also selected
declarations before and after actual expression/application printer
registrations: earlier output remains `q` / `F(0)`, later output is `r` / `G(0)`
when all selections are exported after the later rules exist.

The partial probe results are recorded in
`output/acceptance/printer-integration-without-pattern-results.json`. They are
conditional evidence, not a passing result for the full checked-in fixture.
The temporary source directory was removed after execution; the generated plan
retains its captured source bytes. Production/profile owners have the isolated
failures and are correcting them.

The final vendor checkpoint independently passes all tests in
`tests/printer_structure/Structure.lean`, including safe generated-source
escaping for Unicode and TeX metacharacters. The legacy whole-expression
fallback option now uses typed `isFallback`, not marker-string detection.

The unknown-constant profile branch still needs its terminal fallback spelling
changed from `PrintUnsupported` to safe generated code at the tested checkpoint;
typed fallback evidence already survives through canonical binder and group
fragments. This is tracked with the profile owner and must be checked again
before claiming consumer-ready fallback typography.
