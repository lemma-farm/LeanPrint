# Coercions as part of their main object

The first coercion demonstration contained only the instance. Even when an owner
was selected with it, the planner used an editorial group of peers: the PDF showed
a range such as “1–2”, followed by another prominent Lean identity. That did not
express the requested subordinate relationship. This change makes that distinction
part of the shared planned document, rather than asking each renderer to infer it.

## Representation and composition

`PlannedBlock.attachedDeclarations` contains one complete `PlannedDeclaration`
owner and an ordered array of `PlannedAttachment` records. Each attachment has a
caption and its complete declaration. Editorial groups continue to represent
peers; the source document's `Block` type is unchanged. The planned node is also
usable by other trusted composition policies without adding coercion-specific
branches to browser or PDF rendering.

The automatic policy attaches a recognized direct projection coercion only when
it immediately follows its structure owner. It matches the existing typed owner
identity, never a printed name. Consecutive matching coercions can share the same
owner. Prose, a different declaration, section/inclusion boundaries and authored
editorial groups stop automatic attachment. Planning recurses inside sections and
inclusions, but never relocates their contents. Hosts can turn the policy off with
`attachProjectionRelationships := false`.

Every declaration is planned before composition. Its occurrence key, binding IDs,
source evidence, original definition and coverage entry therefore survive
unchanged. We deliberately retain the attachment's full context: equal printed
parameter names do not establish binder identity or justify hiding additional
hypotheses. Avoiding repeated parameters would require an explicit, checked
context mapping; that is outside this change.

## Adapter responsibilities

The native Verso TeX body emits one primary heading/number for the owner, then an
indented, captioned subsection for each attachment. The generated instance name
is not another prominent heading. Every attachment still has separate start/end
anchors and its full mathematical statement. Its own requested page break is
honored. The sample article's continuation metadata associates those distinct
anchors with the owner title and attachment caption.

`nextDeclarationOffset` counts all source occurrences. `nextHeadingOffset` counts
primary numbered objects. Hosts composing independent fragments pass both next
offsets; omitted `headingOffset` defaults to `declarationOffset` for compatibility
with existing hosts that do not use attachments. The generic Verso projection
retains the full owner and puts captioned attachment contents in a built-in
blockquote, without requiring upstream Verso changes or a particular genre.

The shared browser renderer nests attachment sections inside the owner's section.
Each retains its own source disclosure, assumptions, macros, semantic reference
targets and navigation context. The exact canonical packet is unchanged by
rendering. Styling controls the hierarchy; it does not recognize coercions.

## Contract and host adoption

Composed objects require schema 3, contract **5**. Ordinary documents still use
contract 3, and standalone typed projection relationships still use contract 4.
Both strict decoders validate complete owner/attachment declarations, captions,
ordered coverage and binding/source invariants. Older versions explicitly reject
the new node instead of silently flattening or dropping it.

LiveVerso must update its compiler and browser adapter together and accept
versions 4 and 5. `mountLeanPrint` accepts a composed object packet;
`mountDeclaration` continues to accept exactly one declaration. Alternatively,
LiveVerso may keep independent singleton updates and place a relationship mount
inside its owner's host-owned subsection using `projectionRelationshipOf`.
The host resolves repeated owner occurrences using its own occurrence IDs.
Nothing here changes LiveVerso's source selection or incremental worker.

## Evidence and limits

Checks passed: **134 Node tests, 80 shared native/browser contract cases, 58
Chromium checks and 5 architecture checks**. Compiler/core and native adapter
fixtures also pass. Node, Chromium and Lean checks used the staged source,
excluding unrelated concurrent worktree changes. Source-only temporary overlays
reused the existing dependency and build trees and were removed after validation.

The dedicated compiler fixture checks singleton/composed equivalence, stable
occurrence keys across composition policies, prose boundaries, repeated/reordered
selections, and preservation of an instance's additional hypothesis. A real frozen
CKN fixture selects `SuitableWeakSolution` together with its `CoeOut` command,
checks complete coverage and native round-trip, and generates the example packet.

The native adapter test checks one primary heading, consecutive primary numbering
across independent fragments, distinct owner/attachment anchors, ordered trace
paths, article continuation captions, and nested Generic output in both Manual
and Blog Page genres. It also checks that restarting primary numbering does not
suppress a requested page break after earlier declarations. Browser tests use real KaTeX and Chromium, including source
disclosure and navigation from a subordinate declaration. Shared malformed
packets exercise both native and browser decoders.

The real CKN object has complete two-occurrence coverage and zero fallback
occurrences. Its PDF passes strict layout checks, fits on one page and was
visually inspected alongside the browser output. Their semantic traces match
exactly (34 events).

Validation results and rendered artifacts are recorded in
`output/projection-coercion/attachment-*` and
`output/pdf/ckn-suitable-solution.pdf`. The PDF is an owner-plus-coercion example,
not a newly generated full CKN paper. These checks do not certify an upgraded
LiveVerso installation or all historical PDFs.

An independent Sol source review found no remaining blocker in context/identity
preservation, numbering, decoder validation or adapter boundaries. It did not run
builds or visual tests. The design follows the user's requested object hierarchy;
printing continues to use Kyle Miller's LeanTeX and Verso's public adapters.
