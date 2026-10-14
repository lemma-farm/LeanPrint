# LeanPrint ProofWidgets adapter

This optional Lake package registers an `ExprPresenter` named **LeanPrint mathematics**. Import `LeanPrintProofWidgets` in a Lean file, then select that presentation for an expression in a ProofWidgets expression presentation panel. It calls `LeanPrint.render` in the expression's original local context, and displays the resulting TeX through ProofWidgets' `MarkdownDisplay` component. If printing fails or returns an unsupported formula or Lean code fallback, the presenter shows escaped Lean source as code.

For example, a file can import `ProofWidgets.Component.Panel.SelectionPanel`, open `ProofWidgets`, and wrap a tactic block in `with_panel_widgets [SelectionPanel]`. Shift-click an expression in the goal and choose **LeanPrint mathematics** in that panel.

The package pins ProofWidgets4 at `4c70ac059693669e5756e32a7a94b57ee1e99dc5`, matching the compatible dependency used by AnalysisDefs with Lean `v4.35.0-rc2`. Its Lake dependency on `../..` keeps the adapter separate from the Lean-only core. Importing the adapter is opt-in; the package does not register a panel widget or alter LeanPrint's document data.

ProofWidgets presentations are computed through Lean server RPC for a live editor expression. The RPC reference and its local metavariable context are tied to that editor session. For durable documents, export LeanPrint's typed `Formula`/`Document` data and render it with a document adapter; do not persist the ProofWidgets HTML or an RPC reference.

Run the focused check with a prepared dependency environment using `python3 scripts/build.py packages/proofwidgets/tests/Presenter.lean` from the repository root. The script's source roots must include `packages/proofwidgets` and the matching ProofWidgets `.olean` path must be available in `LEAN_PATH`; normal Lake builds can also use the package's own manifest.
