# Environment-owned typed presentation callbacks

14 October 2026. Implemented in `LeanPrint/Hooks.lean`; migration consumers live
in `LeanPrint/Registry.lean`, the Mathematics and SpaceHierarchy profiles, and
the Analysis project profile.

## Contract

Each callback family has a Lean type alias and an initialized `Hook` handle.
The handle identifies a `ScopedEnvExtension`; it does not contain a mutable
callback reference. The extension serializes callback declaration names and
numeric priorities. Lean evaluates each declaration against the family's named
type when registering it and when reconstructing the imported extension state.
Closures reside only in that environment's state. A registration in another
environment cannot replace them.

For example, `@[print_binding] def myBinding : BindingPrinterCallback := ...`
registers a global callback. `attribute [local print_binding 2000] myBinding`
activates a local higher-priority registration; ordinary section exit restores
the previous state. `@[scoped print_binding]` records a namespace-scoped rule
activated by `open scoped`. Standard Lean scope/import machinery controls these
operations. Hook handles and attribute implementations are initialized once,
as Lean requires for extension registration; their initializer contains no
profile callback and supplies an empty initial state.

Dispatch order is descending numeric priority (default 1000), then latest active
registration. Imported module and entry ordering comes from Lean. Equal-priority
ties explicitly compare entry indices, without relying on sorting stability.
`Hook.entries environment` exposes declaration/priority evidence and callbacks;
`getAll` exposes the ordered callbacks in the current request environment;
`get` chooses the first callback. `get` does not try another callback after a
selected callback returns `none`: that fallback policy belongs to a typed
consumer. Both imported profiles remain available in the ordered registry.

The migrated families are name rendering, binder patterns, checked pattern
sources, binding rendering, restriction recognition, sequence presentation,
quantified conjunction chains, predicate scope, definition scope, binder groups,
and structural expansion. All eleven former `IO.Ref` callback setters are gone.
SpaceHierarchy explicitly composes its space groups with Mathematics' bounded
binder rule, at priority 1100, instead of capturing a previous process-global
callback at initialization. Name rendering retains its escaped literal fallback
when no profile callback is active.

Selected document entries additionally capture `ProfileSnapshot`. Its portable
fields contain the active callback declaration names/priorities and complete
`tex_name` / `tex_notation` maps. Replaying a selection reconstructs callbacks
against checked declarations and uses authoritative annotation maps: absence at
selection time remains absence even if a later command adds an annotation.
Declaration-local parameter aliases use the same frozen metadata. No closure or
Lean environment is stored in the persistent selection entry. Existing selection
fields separately retain native notation, views and scoped presentation metadata.

Declaration selection with `@[tex]` runs at Lean's public `afterCompilation`
attribute phase. Name/notation metadata runs at `afterTypeChecking`, so both
`@[tex, tex_name ...]` and `@[tex_name ..., tex]` capture the complete sibling
metadata before selection, while later separate annotation commands remain
nonretroactive. `tests/profiles/SelectionOrder.lean` checks actual exported names
and binders for both orders and for a later annotation; it passed against the
coordinated compiler checkpoint with `LeanPrint.Presentation` supplying the
mathematical free-variable printer. The standalone compound
command `attribute [tex, tex_name ...] declaration` follows Lean's ordinary
left-to-right attribute command behavior; put metadata before selection in that
form. No command dispatcher replacement is needed for declaration annotations.

## Validation

Run `python3 tests/test_profiles.py`. The test compiles only the Lean-only hook
module, vendored Lean-only printer support, registry and small fixtures into one automatically cleaned temporary directory;
it copies no dependency trees and writes no shared build artifacts. It passed
on the pinned Lean 4.35.0-rc2 toolchain on 14 October 2026.

The tests independently assert:

- Two separately compiled profiles both survive import; the later import wins
  an equal-priority tie.
- Numeric priority overrides later lower-priority activation.
- Local attribute registration and `open scoped` restore the previous callback
  after their section closes.
- A captured environment keeps its callback after a later local registration,
  and `withEnv` resolves the callback from that exact snapshot.
- Registering a declaration with the wrong callback type fails immediately.
- A snapshot containing a section-local callback survives module serialization
  and restores that callback after the section has closed and the module is
  imported elsewhere, without mutating the current environment.
- Name annotations, notation annotations and parameter aliases added later are
  absent from an earlier snapshot; a later snapshot preserves all three.
- One process independently loads A, B, an empty profile environment, and A
  again. A remains A after B is loaded, the empty environment remains empty,
  and import history does not influence the repeated A import.

These tests establish the registry's scope and import isolation, not complete
mathematical output parity. The shared migration corpus and full-output gates
remain separate evidence, reported by the main build and acceptance run.

## Trust and API boundaries

Like Lean's elaborator attributes, the generic initializer is unsafe because it
connects a Lean runtime type to a declaration name. Each concrete family must
name its actual callback type. `evalConstCheck` validates registered declaration
types; it does not certify arbitrary presentation code or authored TeX. The
registry does not rewrite expressions or interpret backend strings.

An immutable environment is necessary but not sufficient for request identity:
the caller must retain and use the intended environment, options and source
snapshot. The runtime envelope remains responsible for cancellation and stale
publication checks. Attribute erasure is currently unsupported and produces
Lean's standard unsupported-erasure diagnostic; local scopes are the supported
way to override a registration temporarily.
