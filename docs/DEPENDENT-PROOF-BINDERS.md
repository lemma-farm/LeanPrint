# Named proof indices in logical documents

A dependent proof binder is not always an anonymous premise. For a family
`A : P → Nat`, the theorem `∀ (h k : P), A h = A k` can display `A(h) = A(k)`.
The logical document must then bind both names. Previously the `dependent`
metadata was ignored and the document displayed `If P; P`, leaving the indices
unbound. The original elaborated type and its dependency flags were correct.

This change is based on the separately reviewed grouped-structure-premise fix
`b7f8ecb`. It leaves that commit and the canonical pin unchanged. It changes only
logical presentation and compact binder text; it never rewrites the original
source/type tree or turns proof-dependent functions into new mathematical aliases.

Explicit and ordinary implicit dependent proof binders remain named universal
binders. A compact group that would hide such a name uses the ordinary binder
path. Proof-independent hypotheses keep their premise trees. A proof-valued
instance used only in hidden elaboration, such as the `Fact (1 ≤ p)` needed by an
Lp norm, stays an anonymous mathematical assumption. If an instance name actually
occurs in a displayed type or value, semantic fragment binding IDs retain its
binder. TeX spelling and hidden kernel argument references are not used to infer
that visible role. Opaque fallback/legacy text is conservative.

`tests/compiler/DependentProofBinders.lean` covers compact exported binders,
carrier dependencies, later scopes, shadowing, grouped names, original source
retention, and hidden versus visible proof instances. The existing
GroupedStructurePremises, CompactLambda, InstanceContext and DeclarationAPI
checks also pass through direct Lean with private setup/output artifacts.

The companion AnalysisDefs profile preserves proof arguments in actual family
applications and dependent carriers. It is separate from this native change;
correct binder scope cannot repair a formula printer that already erased `h`
from `A h`. Conversely, correct formula TeX cannot repair an unnamed native scope.
Separate control replays across 160 contexts from all nine accepted AnalysisDefs
batches show no type or display changes from this native patch alone. The optional
profile's effects are separately recorded in the companion evidence. Admission
still requires independent tooling/source and fresh native-PDF review.

## Definition and instance scopes

A visibly referenced proof or instance parameter must be introduced by name in
its definition context. The original defining head, including authored symbolic
names and templates, remains unchanged: the context scopes the whole equation.
Proof irrelevance permits a template to omit proof arguments, while distinct data
arguments retain their existing explicit display and dictionary fidelity checks.

Raw parameter evidence retains its original `isProp` and `instance` flags.
`displayIndex` records the derived presentation role; `proofIndex` remains true
only for propositional indices. A visible nonpropositional instance is a named
parameter without becoming a proof. The logical forall path similarly names
instances referenced by typed displayed fragments, while hidden implementation
dictionaries remain structural assumptions. This binding rule does not authorize
erasing or identifying distinct dictionaries or invent mathematical notation for
unsupported classes.

## References across a whole defining equation

The defining head keeps its typed fragments, including dictionary qualifiers.
Namedness is derived from every displayed role: head, body, authored root,
result type, parameter types, and other parameter introductions. A proof or
instance used only in a qualifier still needs a named introduction; a proof
unused throughout the entire equation may remain anonymous.

`validateVisibleOuterBindings` checks typed references against the declaration's
outer telescope and the owners introduced in each displayed binding. It rejects
a known outer identity without an introduction. Printer-local inner identities
remain the responsibility of their scoped expression/binder presentation;
opaque unsupported fallback remains a separate fail-closed coverage result.
This validator does not infer binding from TeX spelling or inspect hidden raw
kernel arguments as though they were displayed references.

## Compact-group introduction certificates

The optional `print_binder_introductions` hook certifies proof/class identities
introduced by a particular produced group. The existing three-field group record
is unchanged. Certificates must refer to the group's actual source slice and to
typed identities present in that exact rendered group; domain code must bind a
certificate to its own group tree, not merely a coincidentally equal range.

Ordinary source data in a compact group require explicit source-owned
introduction certificates, even when unused in the continuation. A typed
reference is a use, never an introduction: the condition `n > 0` does not bind
`n` as a natural number. Every source identity mentioned by a proposed group
also needs a genuine introduction certificate before that group can be used.
Otherwise the individual typed binder path is used. Proof/class names mentioned
by a rejected group retain their individual named role; rejecting a group must
not turn those values into anonymous premises. Genuine certificates and
structured proof-premise semantics remain separate and preserved.
Without navigation identities, compact groups are conservatively bypassed.

Certificate callbacks participate in callback provenance and selection-time
profile capture/restoration, including authoritative absence. Aliased declaration
types use the same opened-telescope builder as ordinary declaration types.
