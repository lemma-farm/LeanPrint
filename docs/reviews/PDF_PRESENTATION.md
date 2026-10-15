# PDF presentation restoration

**Later audit:** [PDF regression audit](PDF_REGRESSION_AUDIT.md) supersedes this
checkpoint's visual verdict. Fresh extraction against the frozen publication
PDFs exposed regressions that the saved-export review below missed, including
raw Lean conditions, hidden CKN field prose, logical words in the gutter, and
lagging running heads. The counts and hashes below describe the earlier build,
not the final repaired output.

The migration lost useful editorial and physical layout behavior. The main
comparison is the preserved `coarse-de-giorgi-mathlib.pdf`; KdV is a second,
smaller case. This work restores the useful behavior through the shared plan
and native Verso adapter, without changing AnalysisDefs, LiveVerso or Verso.

## Evidence and scope

The [capture manifest](../../tests/corpus/manifest.json) records a non-atomic
dirty-working-tree snapshot at 2026-10-14 17:32 UTC, with AnalysisDefs HEAD
`3d715e08`. The preserved Coarse Mathlib and KdV PDF bytes still match their
manifest hashes. The source checkout has advanced since that capture: its
current renderer and newer Navier output are not interchangeable with the
frozen baseline. Later curated field groups and conventions are not counted
as migration losses here.

The comparisons use preserved LeanPrint `output/targets/*/legacy.json` input,
replanned with the revised core. No theorem-owner source re-extraction or
upstream edits are needed. The previous LeanPrint PDFs remain in
`output/targets`; new examples are in `output/pdf`.

| Observed loss | Cause and repair | Owner |
| --- | --- | --- |
| Structured definition exposition replaced by a large equation | The planner retained supplied presentation but selected it only for proposition definitions. Supplied presentation now wins for every definition. | Core plan |
| Repeated definition introduction | The header and definition body independently selected raw signature/LHS. The plan now selects one explicit introduction and retains both originals as evidence. | Core plan |
| Repetitive field prose | Consumers used raw field docs directly. The plan selects caption/description; source-only field docs are the default, with an explicit display policy. | Core plan |
| Long vertical stacks of short fields and quantifiers | Native layout lacked the old compact alternatives. One traversal builds measured alternatives; actual width and height decide placement. | Native TeX body |
| Poor code wrapping and inconsistent prose whitespace | Small explicit text/code/math tokenization restores breakpoints and normalization while preserving paragraph boundaries and authored math. | TeX prose adapter |
| Heavy text face and missing running heads | The article now uses Latin Modern with Unicode fallback and page-reference-based section/continuation headers. | Example article host |

In Coarse Mathlib, seven definitions have a supplied structured presentation
that the old LeanPrint planner ignored: `TestFunctions`, `openCube`,
`openKuhnSimplex`, `triadicCube`, `weightedSobolevSpace`, `weightedSolutions`
and `weightedSubsolutions`. They are regression subjects, not special cases in
the implementation. The selection rule applies to every `Definition`.

The earlier suspicion that paragraphs were universally lost was not supported:
raw blank lines already produced TeX paragraphs. The actual restoration is
controlled whitespace normalization and code breaking, with paragraph and math
preservation tests.

## Architecture and compatibility

This is deliberately not a PDF-only cleanup pass. LeanPrint owns selected
mathematical exposition, the host owns surrounding composition, and the adapter
owns physical layout. LiveVerso should consume the resulting plan rather than
repeat suppression or introduction heuristics. A visual-paper plugin can use
the same content in its own panels; none of this imposes article pagination on
it.

The schema remains 3; its wire contract becomes **version 3**. Two small records
make the shared editorial decisions explicit:

- `PlannedField.presentation`: `caption`, `description`.
- `PlannedDeclaration.introduction`: optional `signature`, optional `lead`,
  and `label`.

The original field docs, signature, defining LHS, body, binding identities and
source evidence remain intact. No string comparison tries to prove that a doc
is redundant or that two formulas mean the same thing. The default definition
signature is its defining LHS, when present; a distinct original declaration
signature remains metadata. The optional `Core.Policy.fieldDescriptions`
selects `.sourceOnly` or `.display` before rendering.

Native, browser, generic Verso and the independent Python oracle use the
selected records. Readers still accept v1/v2 and preserve those packets'
historical selections. They do not replan historical packets to match new
defaults. Traces use `/introduction/signature` and `/introduction/lead` across
all accepted versions. Deploy the new reader before a producer emits v3.

The TeX projection builds a block and optional compact alternatives from one
logical traversal. Formula/binder trace events are recorded once, even when
TeX tries multiple physical layouts. Width and height are measured at the
actual host line width; formulas are not scaled down. Running-head registration
is emitted by the article host outside measurement boxes and uses the body's
public anchor resolver, including host namespaces.

## Configuration

The article example accepts `--spec FILE.json`; see the runnable
[example and settings](../../examples/pdf/README.md#aesthetic-specification).
There are three separate sections:

| Section | Meaning | Valid input |
| --- | --- | --- |
| `presentation` | Shared labels and field-description selection | Source schema 1/2, before planning |
| `body` | Compact physical rows | Source or saved plan |
| `article` | Font family, body size, running headings | Source or saved plan |

Partial settings merge into typed Lean defaults; unknown keys and invalid
types fail. A presentation override on a saved schema-3 plan is rejected.
JSON uses the existing Lean parser; no YAML dependency or alternative document
framework was introduced.

## Regression discipline

Some migrated tests had weakened the old behavior: one required previously
suppressed field docs to appear, code expectations dropped underscore
breakpoints, and compound gaps/continuation checks no longer established the
visible result. The restored tests preserve the original intent rather than
requiring the original macro names.

Physical tests inspect PDF text positions for compact versus expanded rows,
retain exact formula traces across fit alternatives, and stress tall formulas,
narrow widths, compound siblings and long declarations. Core tests exercise
supplied/absent presentation, proposition/non-proposition definitions, distinct
original signatures, both field policies and historical packet projection.
Shared native/browser cases reject malformed v3 records and invalid references.

The full-corpus review exposed two additional physical composition bugs:
enumeration markers could overlap semantic captions, and an introduction
caption could disappear before an unlabeled group. All first rows now use one
prefix rule: the list marker owns the gutter first, then an outer introduction,
then the row's own label; remaining captions appear inline in order. Measured
alternatives isolate measurement but preserve state consumption when actually
rendered. Position and exactly-once tests cover both cases, including the next
row. No declaration name participates in these rules. Article registrations
also use separate TeX lines rather than one line large enough to exceed
LuaTeX's input buffer on Navier.

The independent architecture review also found that an empty selected field
caption produced an empty heading in browser/Python output but none in native
TeX. All consumers now suppress that heading while retaining selected prose,
source evidence and the identical formula trace. The review otherwise found
no concrete defect in the inspected abstraction boundaries.

## Results and remaining limits

| Document | Frozen old PDF | LeanPrint before this work | Restored PDF |
| --- | ---: | ---: | ---: |
| Coarse De Giorgi Mathlib | 21 pages | 32 pages | 21 pages |
| KdV | 3 pages | 4 pages | 3 pages |

Equal page counts are a useful density check, not proof of visual equality.
The primary PDFs were reviewed on every page using contact sheets and enlarged
pages covering definitions, inheritance, nested conditions, fallbacks and
continuation headings. The [portable evidence record](PDF_PRESENTATION_EVIDENCE.json)
pins input, plan, renderer and output hashes and records the remaining corpus
review results.

Validation for this change includes:

- All ten PDFs render with strict layout checks. All 330 pages were inspected
  in contact sheets, with enlarged representative pages. Native and browser
  mathematical traversal traces agree exactly on all 16,278 events.
- All ten preserved source packets replanned: 1,054 declaration occurrences,
  26 supplied presentations selected, with input hashes unchanged. All 48
  plan/provenance checks for the eight frozen publication snapshots pass.
- Core planning/decoding, the actual long-set extraction regression, compiler
  selection/presentation-context fixtures, and 43 shared native/browser contract
  cases pass. The browser suite passes 81 Node tests and 29 Chromium checks.
- All 30 physical-layout, pagination and article-specification tests pass on
  the final renderer. The 25 migrated layout methods retain their frozen
  inventory while strengthening the physical assertions.
- Native embedding preserves independent anchors and numbering. Manual,
  Blog, literate, reference-fallback, interactive and pinned Slides probes pass.
  The independent Python rendering oracle and 37 quick architecture/corpus
  checks pass. The full validator now includes the article specification gate.

The focused physical suite is reproducible with a configured LuaLaTeX/Poppler
runtime and the built optional CLI:

```sh
LEANPRINT_NATIVE_COMMAND='["packages/verso/.lake/build/bin/leanprint-tex"]' \
  python3 -m unittest tests.test_legacy_layout tests.test_native_pagination tests.test_article_spec -v
```

Explicit Lean fallbacks remain visible, including long `eLpNorm` source blocks.
Replacing them with nicer mathematics requires improving expression
presentation or author-supplied notation, not deleting evidence during layout.
Tall atomic formulas may put their list marker above the expanded display;
they are kept complete and unscaled. Navier reports 172 nonfatal underfull-box
notices across repeated measurement and output; strict checks find no overflow
or missing glyphs. Contact-sheet review cannot certify every
small glyph at full resolution. Full official Blueprint compatibility remains
outside the pinned toolchain's tested scope.

Historical aggregate acceptance reports describe their recorded commits and are
not rewritten as if they validated this change. This pass does not rerun kernel
fidelity proofs or benchmark incremental LiveVerso editing.

## Attribution

The behavior and layout conventions derive from AnalysisDefs' `document.py`,
`layouts.py` and frozen `test_document.py`, under the existing retained license.
The explicit selected-content records, typed traversal and native Verso
construction are LeanPrint work. See [attribution](../ATTRIBUTION.md) for source
hashes, licenses and the distinction between inherited machinery and new code.
