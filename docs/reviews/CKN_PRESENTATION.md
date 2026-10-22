# Standalone CKN presentation repair

The original published PDF was nine pages. Its main defect was not a font or
margin choice: the example used explicit rendering rules for local Lean syntax
that duplicated and overrode the mathematical profile, and automatic source
selection included the notation implementations and two Borel instances.
The resulting document spent several pages on implementation details, repeated
the beta-squared notation, and missed the profile's Hilbert–Schmidt contraction
and squared-norm presentations.

## Boundaries of the repair

- **Authoring:** use `@[renders_transparently]` for aliases whose expressions
  already have mathematical printers. Ordinary Lean notation still elaborates
  exactly as before. The aliases remain in source evidence; they no longer
  establish a competing mathematical convention or a standalone PDF entry.
- **Selection:** use the existing curated-document interface. The annotated
  mathematical declarations plus `#render Rpar` include all 18 definitions,
  structures and theorem statements. The two Borel instances remain in Lean.
  Automatic source compilation still shows unsupported source faithfully;
  there is no global rule silently hiding instances or notation declarations.
- **Lean expression authoring:** use Mathlib's `ContDiff` scope for smoothness
  and supply the Hausdorff measure's domain by its named argument. This avoids
  marking elaboration guidance as additional mathematical type annotations.
  The existing scalar-display option removes scalar subscripts in this paper.
  No definition or hypothesis is replaced with explanatory prose.
- **Shared composition:** repeated restrictions previously appended “with”
  independently. A restriction presentation now states whether its replacement
  already contains conditions. The bridge uses that grammatical information
  to continue a conjunction. It does not parse TeX, reorder binders, or discard
  restrictions. Both PDF and browser consumers receive the corrected plan.

There are no CKN-name checks, PDF substitutions, new dependencies, or new
rendering configuration formats.

## Validation

The release was compiled from a clean source snapshot containing only this
repair, using existing dependency artifacts. The check compared the previous
and revised Lean declarations in separate namespaces: all 18 declaration types,
all definition bodies and structure constructor types were definitionally equal
after renaming the comparison namespace. The three existing `sorry` proofs are
unchanged; this verifies preservation, not a proof of the CKN theorems.

Focused checks cover repeated nonnegative-real restrictions, membership followed
by restrictions, and a natural-number bound whose replacement already contains
“with”. They retain source conditions, witness identity, navigation fragments
and a decodable canonical plan. The positive-real, regularity, pair-membership,
Hölder-extremum, transparent-notation and presentation-context regressions were
also checked. The PDF is rendered through the native Verso adapter, checked for
TeX overflow and missing-glyph diagnostics, and visually reviewed in full. The
result is six pages. The same canonical plan renders all 18 declarations through
the shared browser adapter and real KaTeX (178 render calls), without modifying
the plan; this is a rendering check, not a LiveVerso editing-session test.

To reproduce with the installed CLI:

```sh
leanprint examples/papers/CKN.lean
```

The example remains self-contained with LeanPrint and Mathlib. It does not
require AnalysisDefs. This repair does not alter the mathematical formulation,
replace the PDF layout system, or claim a full legacy-corpus regression run.
