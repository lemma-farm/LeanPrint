# PDF regression audit after fresh source extraction

This is the `350f7f5` checkpoint. [The later current-manuscript repair](NAVIER_STOKES_UPGRADE.md) reruns the frozen targets after additional shared-model and layout changes; its page counts and checks supersede this checkpoint's counts for current code.

This review supersedes the visual verdict in [PDF_PRESENTATION.md](PDF_PRESENTATION.md).
That checkpoint replayed saved exports and missed presentation losses already
present in those exports. Here the source-backed target runner re-extracted the
preserved corpus, planned it, and rendered ten PDFs with strict layout checks.
Final host and body presentation changes were then replayed from those same
fresh exports; the original source-export report and final render report are kept at
`output/regression-audit/targets-source-export.json` and
`output/regression-audit/targets.json`. Both runs passed all ten targets.

## Comparator and method

The [frozen corpus manifest](../../tests/corpus/manifest.json) pins the old
AnalysisDefs PDF capture. Seven available old PDFs still match their recorded
SHA-256 hashes. The old Navier–Stokes PDF in the current AnalysisDefs checkout
does **not** match its captured hash, so its current pages are only a qualified
reference, not a valid frozen before/after comparator. The CKN source-reference
PDF and Render Guide have no matching old publication PDF.

The comparable publication pairs are CKN expressions, CKN targets, Coarse De
Giorgi, Coarse De Giorgi Mathlib, Heat, KdV, and Coordinate Patterns. All their
numbered declaration headings remain present and in order. Page counts are
respectively **5→6, 4→4, 18→18, 21→19, 1→1, 3→3, and 1→1**. A page-count
difference is a typography/density signal, not evidence that a declaration
was omitted. The final ten PDFs contain **320 pages**; every page has content,
and extracted text stays within page bounds.

## Repairs and ownership

| Visible loss | Reusable cause and repair | Layer |
| --- | --- | --- |
| Coarse theorem conditions printed as long qualified Lean source | Delayed exports restored notation but not the active scoped instance environment. Each selected entry now captures/restores that environment before mathematical printing. The two Coarse documents now have zero selected fallbacks, down from nine each in the earlier LeanPrint plans. An explicit alternative dictionary still remains visible. | Compiler/export |
| Compact `openCube` set-builder became stacked prose | The predicate layout treated a single quantified leaf as multiline. The structural layout decision now separates genuinely multiline predicates and leaves short quantified sets inline. | Math printer |
| `openKuhnSimplex` repeated “the following hold” | The legacy bridge synthesized a continuation from the child group heading but retained that heading. It now transfers ownership of the heading at the point of construction. Distinct standalone headings remain intact. | Legacy bridge |
| CKN field explanations became Lean field names | The selected plan retained authored docs but suppressed them by default. Typed `preferDescription` policy selects prose when present, otherwise the name. The CKN publication host explicitly requests it; the Coarse publications retain their old name captions. | Core policy and host |
| “For every”, “There exists”, “If”, and “Let” sat in the margin in muted sans-serif | Logical rows now use the statement column and normal serif body type; context labels such as “Parameters” retain the gutter. Browser logical words also use normal serif text. | TeX/body and browser projection |
| Heat premises left bullets alone on separate lines | Multi-premise assumptions now use the same measured, bullet-safe child item representation as groups. | TeX/body |
| Adjacent quantified introductions ran together | A joined scope now separates its two clauses with a semicolon in both native TeX and browser HTML. The planned scope nesting and formula trace remain unchanged. | TeX/body and browser projection |
| A section title was stranded at the foot of Coarse Mathlib page 1 | `KeepSectionFirst` measured its first declaration with the section, then the inner `KeepIfFits` made a second, independent page-break decision. The outer measured placement now owns the first block. A compressed five-declaration slice of the real plan preserves this boundary as a physical regression fixture. | TeX/body pagination |
| Running heads lagged section changes or named a later section on the opening page | The embeddable body exposes a section-mark hook. The example article uses TeX page marks for section heads and retains page-reference detection only for continued declarations. | Article host |

These rules use typed scope, source context, plan selection, and host styling.
None depends on a target declaration name, textual formula match, or a change
to Verso or AnalysisDefs. The example article remains a host over the shared
LeanPrint Verso body, rather than a source of shared mathematical decisions.

## Verification and remaining differences

All ten final plans have complete selection accounting: **1,054 declarations**,
with no omitted or unavailable selections. Native TeX and browser traversal
traces agree for every target, **16,262 events** in total. The seven comparable
PDF pairs preserve their numbered heading order. CKN authored field prose,
Coarse mathematical statements, Heat bullets, and the reported KdV/CKN page
heads are visible in the rebuilt PDFs. Coarse Mathlib page 1 keeps “Reusable
geometry” with “Open cubes.” The focused compiler and planner fixtures pass;
the final browser checks pass **89 Node tests, 43 shared native/browser
contract cases, and 29 Chromium checks**. The final native physical suite
passes **33 tests**, including the real Coarse page-boundary fixture; an
additional native PDF test confirms KaTeX compatibility does not alter its
LaTeX alignment option. Task-local
reports and the physical test log are under `output/regression-audit`.

Some typography is deliberately not identical to the old output. The new
`gridOffset` and CKN parabolic-measure formulas show explicit type annotations
written in Lean; the earlier PDFs hid some of them. Removing those annotations
globally would conflate distinct typed expressions. A future printer option can
compact an annotation only when its type is already represented by the chosen
notation. The example article's section marks choose a visible section on the
page; two Coarse page-2 headers differ from their frozen publications, which
used a different first-declaration convention. The new heads still name
sections on those pages.

The frozen-corpus Navier–Stokes plan retains **116 selected fallbacks**. Three visible dense
examples remain around `zhom`, `ρ`, and `rcurl`; contact-sheet review also found
long qualified source stretches around pages 55–67 and 181–189. Its old PDF hash mismatch
prevents a sound claim that these are regressions against the frozen capture.
They remain printer-quality work, not a license to hide unresolved expressions.
The two KaTeX `ι` character-metric messages during browser generation do not
block either renderer, but warrant a separate browser typography check if that
glyph is part of a publication target.

The current AnalysisDefs Navier–Stokes manuscript is a **different, larger
baseline**: its independent upgrade review records 1,087 declarations and
confirmed losses of authored notes, grouping, and glyph presentation, plus
fresh-build/API and historical schema-2 replay failures. This audit's
873-declaration frozen target cannot certify that manuscript. See
[the separate current-manuscript repair review](NAVIER_STOKES_UPGRADE.md) and
`AnalysisDefs/docs/reviews/navier-stokes/leanprint-upgrade/README.md` for its
preserved accepted/diagnostic PDFs. Neither publication replaces the accepted
current PDF without a source-backed strict regeneration and separate review.

The independent `VersoPaper/examples/hcp/NOTATION-AUDIT.md`
distinguishes renderer work from mathematical authoring. Its duplicate
existential/child heading passes through the same legacy bridge fixed above;
the old captured snapshot must be regenerated to observe the repair. Its
run-together joined scopes prompted the shared clause separator. A narrow
`2 \cdot d` can still break after the multiplication sign because the math
printer emits a general product breakpoint. Narrowly deleting that breakpoint
would trade this defect for overfull long products; this needs a structural
break policy and a physical width fixture. The HCP audit also identifies
partially applied notation and repeated expanded objects. Those need authored
function-level notation and checked named definitions, not rendered-text
substitution. The HCP chapter and landscape choices belong to its host.
