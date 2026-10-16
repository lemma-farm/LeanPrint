# LiveVerso CKN browser regression, 16 October 2026

The user reported the current LiveVerso rendering of the coercion instance,
backward cylinders, and singular set in `AnalysisDefsTargets/CKN.lean`.
The installed LiveVerso 0.3.4 browser component is pinned to LeanPrint
`63a7c7078078e82d366b460a00c99a9e7bfb5a9d`. The project's compiler is pinned
separately to `c563d057bff8540dfe5d70e33c2d9cc063955ca5`.
Both include the earlier PDF/composition repair. This finding is an additional
shared-browser defect, not evidence that those repairs failed to install.

## Confirmed regression

The outer `.katex-display` was left-aligned, but KaTeX sets `text-align:center`
again on its inner `.katex` box. LiveVerso's historical light-DOM renderer
styled both boxes. Its host stylesheet cannot reach the new component's
shadow DOM, and the shared component had omitted the inner rule.

With a freshly produced LiveVerso packet and the actual host theme, the first
singular-set condition began 569.73 px to the right of its content edge in a
1370 px viewport. The second began 339.94 px to the right. Both offsets become
zero after the repair. The same packet retains its five and 29 navigation
markers, respectively, with no browser errors.

The shared formula stylesheet now makes the inner box inherit the outer
display's alignment. This applies to formulas in lists, structure fields,
scopes, and standalone formula blocks. It does not rewrite TeX or make a
declaration-specific decision. PDF input, binding identities, references, and
source evidence are unchanged.

## Content comparison

The worker rendered all three declarations from the current source using
LiveVerso's normal automatic compiler selection and existing native cache.
No source, LiveVerso implementation, or installed extension was modified.
The old CKN export still matches its frozen SHA-256:
`10d610a39f1214086c204af2430ff0058897fcc4ba0065e53634a74e518fcca8`.

The backward-cylinder equation is exactly equal to that old export. Joining
the two displayed singular-set conditions with their conjunction also gives
exactly the old predicate, including the negated neighborhood existential,
the two bounds on the Hölder exponent, and the a.e. Hölder norm. The current
instance is intentionally classified as literal source; it is not a selected
definition whose mathematical printer has fallen back. The historical
LiveVerso CKN inventory likewise recorded this unnamed command with zero
mathematical formulas. Improving its editorial inclusion is a host policy
decision, separate from this confirmed alignment defect.

## Verification and handoff

The regression was reproduced by a failing Chromium geometry assertion before
the CSS change. The browser mount suite now checks short and long conditions
at 800 px and 320 px host widths, both with and without navigation fragments.
It checks the leading edge, horizontal scrolling to the final term, and
unchanged canonical packets. All 43 mount checks pass.
The 25 renderer/KaTeX unit tests also pass. Both suites were rerun from the
exact staged source in a temporary source-only directory, reusing the existing
browser dependencies; unrelated worktree edits were excluded.

Fresh packets, semantic comparisons, measured geometry, and before/after
wide/narrow screenshots are in the task-local directory
`output/regression-audit/liveverso-ckn/`. These are targeted evidence for the
reported declarations, not an all-document browser certification.

LiveVerso must rebuild its pinned shared browser component from the repair
revision to expose the fix in the installed extension. No mathematical
compiler update or LiveVerso-specific CSS workaround is needed for this bug.
The report credits the user's screenshot and the existing LiveVerso host
implementation for identifying the missing style boundary.
