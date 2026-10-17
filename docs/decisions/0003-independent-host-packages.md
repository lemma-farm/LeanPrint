# ADR 0003: Independent hosts consume a shared declaration compiler

Status: accepted and implemented at the LeanPrint boundary.

## Decision

LeanPrint, LiveVerso, and the future visual-paper plugin are separate packages.
LeanPrint never imports either host. Optional Verso, browser, and mathematics
adapters stay outside the Lean-only core. Host applications own sessions,
document structure, container identity and user interaction.

The public compiler operates on explicit declaration requests at a captured Lean
environment. Batch export and embedded compilation share typed validation and
planning. The historical extraction bridge can change behind that API.

An editor or reader mounts one declaration packet per host occurrence. Semantic
identity, host occurrence identity, plan addresses and revisions are distinct.
Strict runtime validation precedes rendering and DOM mutation. Navigation is
bound per host through callbacks, never guessed from TeX.

The supported Verso TeX adapter emits reusable content. The complete article
template and LuaLaTeX command are maintained examples and regression consumers.
They do not define a required document framework for other hosts.

## Compatibility and deliberate limits

At this decision's implementation checkpoint, canonical schema 3/version 2
remained unchanged, including its audit evidence. The subsequent
[editorial-selection change](https://github.com/jaumededios/LeanPrint/blob/94b8c15b1e1c7cc88e036151a28d24ed0e6591da/docs/reviews/PDF_PRESENTATION.md) explicitly
advances the contract to version 3 and retains versions 1/2 readers.
Version 1 remains accepted when its redundant index agrees. Existing malformed
browser-only specimens are corrected as test data, not grandfathered into the
contract. A future compact wire format requires an explicit version transition.

The existing full-document mount and complete article renderer remain compatible
entry points. The subprocess compiler remains a standalone/reference adapter.
No persistent editor server, visual-paper application or upstream Verso changes
are introduced into LeanPrint.

See [the host integration contract](../HOST_INTEGRATION.md) for API names,
ownership, migration steps and measurable cutover requirements.
