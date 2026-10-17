# ADR 0001: Shared mathematical interpretation and external host adapters

Status: accepted design constraint from the user, 14 October 2026.

## Context

The existing PDF and LiveVerso systems grew separate layout and compatibility reconstruction paths. Mathematical changes could reach one output without the other. The user requires natural mathematical presentation across Verso forms and no modification of upstream Verso.

## Decision

LeanPrint owns a host-independent mathematical document and shared presentation plan. Mathematical profiles interpret Lean expressions once. Emitters consume that plan and decide typography/geometry only. Verso Manual, Slides, Blueprint/blog/literate integration and editor widgets use external adapters with declared capabilities. Ordinary document structure remains owned by the host.

No copied Verso dispatcher, shadowed upstream module or pending upstream hook is a required dependency. A strict versioned compatibility bridge may ingest old artifacts during migration; it cannot reconstruct absent semantics by backend-specific heuristics or become an alternate canonical engine.

Source, elaborated expressions, generated Lean and authored explanations retain distinct provenance. Imported source unavailability and unsupported mathematics are explicit fallback states, not omissions. Static artifact identity is separate from live snapshot/session identity.

## Consequences

Package boundaries and schema versioning become public API commitments. Geometry may differ between PDF and HTML, but scope, references, restrictions, grouped conditions and connector interpretation must agree. Some host features will need honest fallback until a public extension point exists; this is preferable to concealed upstream coupling but does not count as passing an unimplemented required integration.

ProofWidgets and broader upstream contributions can be added without moving live session handles or genre dependencies into the core. The initial migration can retain proven expression-printing machinery while its legacy interchange is isolated and retired incrementally.

## Verification

Acceptance A01–A04, A13, A16–A18 and independent architecture review enforce the decision. See [specification](../SPECIFICATION.md), [acceptance](../ACCEPTANCE.md) and [inspirations](../INSPIRATIONS.md).

## Implementation refinement: environment-owned profiles and explicit occurrences

The profile feasibility experiment replaced eleven mutable callback authorities with typed scoped environment hooks. `ProfileSnapshot` freezes callback declaration names/priorities and annotation maps for each selected occurrence, including absence of later annotations. This is the accepted registry implementation; process-global mutable callback state is no longer a required compatibility exception. See [the experiment](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/experiments/PROFILES.md).

The plan now distinguishes declaration identity from `occurrenceKey`; consumers must use occurrence keys for document targets. Structured equation operands prevent mixed TeX/Lean fallback text. Navigation fragments preserve target nesting and plain-TeX equality. The production printer now supplies structured ownership directly through `Tex.reference`; legacy marker decoding remains historical ingress only. This is not permission for emitters to infer identity from TeX. Actual extracted-reference/browser checks are recorded in the independent review; complete target/host acceptance remains separate.

## Future publication views

[Visual-paper exploration](../FUTURE_VISUAL_PAPERS.md) preserves this decision: a separate Verso plugin, outside LeanPrint, owns the publication corpus, graph, editorial items, proof steps and figure systems. It consumes composable LeanPrint formula/declaration blocks, typed plans and reference/source/notation metadata. LeanPrint supplies host-resolved navigation identities without acquiring a whole-paper model. This is future design guidance, not a new current-release requirement or an immediate core-schema change.
