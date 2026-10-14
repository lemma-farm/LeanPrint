# ProofWidgets adapter experiment

The installed AnalysisDefs dependency tree contains ProofWidgets4 revision
`4c70ac059693669e5756e32a7a94b57ee1e99dc5` for Lean `v4.35.0-rc2`.
At this revision, `ProofWidgets.Presentation.Expr` defines `ExprPresenter`
(`Expr → MetaM Html`) and the `@[expr_presenter]` registry. The server RPC
restores the expression's environment, options, local context, and local
instances before invoking each presenter. This is the correct entry point for
an editor expression whose notation may depend on local declarations.

The optional package in `packages/proofwidgets` registers one presenter. It
calls the ordinary `LeanPrint.render` compiler with the same `Expr` and MetaM
context as the RPC supplies. The resulting TeX is passed to the existing
`MarkdownDisplay` component, which renders math through MathJax. A failed
compile, unsupported formula, or `\LeanCode{...}` fallback is shown as Lean source in
an escaped HTML text node. No ProofWidgets module is imported by the core,
and the adapter does not duplicate notation rules or rebuild the expression's
meaning from printed text.

This is an expression presentation experiment, not a document transport. The
registered presenter can be selected by an existing ProofWidgets panel, and
that panel obtains the expression by server RPC. RPC references and local
contexts expire with the editor session, so they cannot be saved as durable
document content. LeanPrint's typed `Formula` and `Document` records remain
the durable output boundary. A later live document transport may deliver
those records to a viewer, but this package does not introduce a second
document schema or a browser application.

The focused Lean check uses the elaborated expression `(2 + 2 : Nat)`. It
asserts arithmetic notation and that the presenter returns a MathJax
component containing the exact compiler output. A second expression contains
a local `x : Nat`; it checks that the presenter's mathematical output retains
the local name. These cases check the pinned interface and the adapter
handoff; they do not verify an editor browser's visual rendering or
persistence of RPC data.

The adapter and focused check first typechecked against AnalysisDefs' existing
compiled Export API. They then passed against this repository's newly
compiled `LeanPrint.Export` and the pinned ProofWidgets package, with output
written only to a disposable directory. This validates the new module's
handoff to ProofWidgets; it does not exercise an editor/browser runtime.
