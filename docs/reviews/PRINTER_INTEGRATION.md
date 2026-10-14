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
`x` typography, repeated and shadowed local binders, literal ownership, an
inferred product pattern, a declaration-local parameter spelling, generated Lean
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

Pending the coordinated compiler/profile build checkpoint. Vendor-only tests
are recorded separately in `docs/experiments/PRINTER.md` and do not close the
source-to-plan integration checks above.
