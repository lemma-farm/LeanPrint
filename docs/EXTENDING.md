# Extending LeanPrint

This guide describes interfaces present in the repository, including the explicitly transitional inherited layer. Production export and TeX generation are required to use Lean where reasonable; Python consumers are interim reference/test tools, not the intended production dependency. Native CLI completeness must be established by its own acceptance tests. The root `LeanPrint.lean` imports the typed core only. Importing it does not automatically install mathematical rules, export commands or a Verso genre.

## Build a typed presentation

`LeanPrint.Core.Model` defines the output-independent model:

- `Formula` carries TeX, optional generated Lean fallback, `Origin`, binder references, optional exact `SourceSpan`, display intent and optional evidence. `MathFragment` records text/reference structure; `NavigationTarget` carries an encoded target ID and optional declaration. `FormulaPart` and `EquationParts` keep a mathematical left side and generated Lean right side separate rather than labeling TeX as Lean source.
- `Binding` keeps its identity separate from source/display names, type, optional value and grouped source evidence.
- `Logical` has formula, scope, let-binding and group constructors. `ScopeHeader` distinguishes universal, existential, assumption and custom scopes. `GroupRole` distinguishes sequence, alternatives and equivalence.
- `Declaration` retains context, body, original fields, optional `fieldPresentation`, parent records, source, declaration-local `htmlMacros`, source owner/absence metadata and optional notation preview. Selection identity, semantic declaration identity and planned `occurrenceKey` serve different purposes; repeated `#render` occurrences need distinct output anchors. `Field.binderId` is the dependent record-telescope identity, distinct from its projection/declaration `id`. A grouped field is a presentation alternative, not permission to delete the original fields.
- `Block` supports declarations, prose, formulas, literal source, nested sections and inclusions. `Document` adds ordered blocks and assets.

`SourceSpan` uses UTF-8 byte offsets and exact text. `Origin.literal` means actual source; `Origin.elaborated` means generated display; `.derived` records a rule and sources; `.legacy` explicitly marks inherited evidence. A `leanFallback` is not an exact-source claim. An adapter must not fabricate spans from pretty-printed expressions.

Pass a `Document` to `LeanPrint.Core.plan` from `Core.Plan`. The optional `Policy` supplies shared labels such as “For every” and “Parameters”. `planLogical` and `planDeclaration` are available for smaller units. Planning retains the original declarations in `PlannedDeclaration.original` and serialized `logicalEvidence`. `PlannedDocument` serializes as schema 3, with ordered `blocks` and a flattened declaration index. Backends should use the blocks for document order; the index is not a replacement for sections, inclusions or prose.

`LeanPrint.Core.Validate` checks source-span byte lengths, supplied reference scope, dependent binding/field order and duplicate identities. The checks validate supplied evidence: an empty reference list from a lossy legacy input does not establish that the formula is closed. `validate` checks a `Document`; validate again at trust boundaries rather than assuming JSON shape alone guarantees fidelity.

Planning emits structural hints such as `compactBody`, `joinNextScope` and `inlineCandidate`; it does not measure browser or TeX width. Consumers decide physical placement without changing scope, assumptions, original field coverage or mathematical notation.

These data types are an evidence-carrying interface, not a proof that arbitrary TeX means the same thing as a Lean term. Check invariants where data enters the model, and test backend preservation independently.

## Register mathematical presentation

The inherited author API is implemented in `LeanPrint.Registry` and `LeanPrint.Notation`:

```lean
@[tex_name r"F" names := (x := "t")]
def displayExample (x : Nat) : Nat := x

@[tex_notation r"G(@x@)"]
def templateExample (x : Nat) : Nat := x
```

`tex_name` changes a declaration's mathematical name. Optional `names := (...)` entries name actual declaration parameters; they are resolved to local-variable identities, so a nested binder with the same spelling does not inherit the alias.

`tex_notation` names template operands by Lean parameter name. Every explicit non-proof parameter must occur; unknown or omitted operands are rejected. `(prec := n)` sets expression precedence (default 1024). Argument occurrence validation does not prove the template's mathematical meaning or prevent malicious TeX from concealing content; notation remains trusted presentation code.

`attribute [local tex_name ...]` and `attribute [scoped tex_name ...]` use ordinary Lean attribute scopes for imported declarations. Global declaration-owned attributes belong at the original declaration. `tex_field_name` applies only to a structure projection and names a bound schema component; it is distinct from projection notation, which must retain the record receiver. Its string must be nonempty and have no template slots.

For native Lean notation, import `LeanPrint.Notation` and attach `renders_as`:

```lean
@[renders_as r"\ensuremath{\mathbb N}"]
local notation "NatDisplay" => Nat
```

Templates with operands use `#1`, `#2`, etc. in notation operand order, not expanded constant argument order. Each operand must occur. `(priority := n)` controls matching priority (default 1000); larger values win, and the most recently activated rule wins ties. The registry is scoped. The RHS is elaborated to a typed pattern, and each attempted match uses isolated metavariable state. Equivalent expressions can match the notation even when the author used another spelling: typed matching is not source-spelling recovery.

For custom low-level rules, the inherited machinery exposes `LeanTeX.latexPP` and the LeanTeX rule syntax. `LeanPrint.textOf` prints an expression; `atom` and `row` construct printer output. Keep general mathematics in its profile and paper names outside generic extraction. Inspect existing profile rules and their negative tests before registering a new one.

Typed profile hooks now live in `LeanPrint.Hooks`, using persistent scoped environment extensions instead of process-wide callback references. A `Hook α` registers checked declaration names and priorities; `Hook.get` selects the highest-precedence value, `getAll` supports explicitly composed partial rules, and `snapshot`/`restore` retain activation evidence. Callback implementations remain Lean declarations; closures are not serialized. Registration happens through the attribute associated with the hook (for example `@[print_binder_group]`), with ordinary local/scoped attribute behavior.

`Registry.ProfileSnapshot` captures named hooks and declaration-owned annotations at selection time. `Export` separately retains notation, view and field-name state. See [profile experiments](experiments/PROFILES.md) for the implemented isolation tests. Selection now also stores/restores `LeanTeX.PrinterSnapshot` for expression/application dispatcher registrations. This is not a blanket verification claim: the independent [architecture recheck](reviews/ARCHITECTURE_RECHECK.md) tracks later-rule priority/tie/erase execution and other remaining capture obligations. New registries must be included in selection-time capture, not read opportunistically from the final environment.

## Preserve source and explicit annotation intent

`LeanPrint.Source` captures source through Lean command ranges. The local `sourceEntries` list controls reference-document selection; persistent `authoredSpans` retains ownership across imports for explicit `#render` selections. An unavailable span remains distinct from generated Lean text and needs an honest absence reason. Its elaborator wrappers mark explicitly authored type ascriptions and coercion syntax with `LeanPrint.explicitType` metadata, while leaving inferred types and inserted coercions unmarked. The marker is presentation evidence, not a kernel-semantic distinction.

A consumer must never infer that a type annotation was written merely because Lean knows the expression's type. Test `(0 : Nat)` against an inferred zero and retain the distinction through compact exports. Source reference mode must use captured text; generated fallbacks are separately labeled.

## Select declarations and migrate existing documents

`LeanPrint.Export` currently provides inherited commands:

- `@[tex]` or `@[tex "Title"]` selects a declaration.
- `#render name` (optionally `as "Title"`) selects an existing declaration, including an imported one.
- `#export_document pretty "file.json" title "Title"` exports the polished selection.
- `#export_document reference "file.json" title "Title"` exports reference entries. The bare command defaults to reference.

The inherited exporter and `LeanPrint.Bridge.LegacyDocument` retain legacy JSON and logical decoration during migration. Their existence is not evidence that every source command, scope provenance record or reference entry has already been converted to the new typed contract. Keep migration interpretation on the Lean side; do not build a second mathematical decoder in a backend.

## Integrate Verso without modifying it

`LeanPrintVerso.Generic` offers `formulaInline`, `formulaBlock`, `literalInline` and `paragraph` polymorphic in `Verso.Doc.Genre`. These use native math/code/text nodes. A native math node carries TeX only, so keep the original `Formula` alongside it if provenance or navigation is needed.

`LeanPrintVerso.Manual` registers external block and inline formula extensions with native HTML/TeX callbacks and CSS assets. Its `formulaBlock` and `formulaInline` retain the serialized `Formula` in extension data. These are formula adapters, not a claim that an entire mathematical document, live editor or all slide features have been integrated.

The TypeScript `LivePlanClient` is a version/cancellation publication gate with a caller-supplied compiler callback; it is not by itself an unsaved-buffer Lean host. Likewise fragment event dispatch does not establish that all extracted local IDs resolve to source targets. End-to-end live/hover acceptance requires the concrete compiler, bounded scheduler, rendering and navigation host to be exercised together.

A new genre should first use generic nodes where possible, then its public extension points when richer behavior is needed. Do not replace a genre's dispatcher or copy upstream private handling. Preserve source provenance, render errors and any unsupported boundary explicitly.

## Validate an extension

Map the change to the relevant [feedback requirements](FEEDBACK.md). At minimum, provide one intended case and one meaningfully nonmatching case; assert original binder/field/source retention; exercise independent consumers if shared presentation changes; inspect real output when geometry changes. For an unfamiliar backend command, record support explicitly rather than allowing TeX/HTML to disagree silently.
