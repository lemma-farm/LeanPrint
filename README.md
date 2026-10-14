# LeanPrint

Reusable mathematical presentation for Lean: one mathematical model for TeX/PDF, Verso document genres, and interactive views.

This repository is under active construction. The specification, feasibility evidence, regression corpus, and validation results are developed together. No completeness or compatibility claim should be inferred before the acceptance report is published.

## Design constraints

- Preserve elaborated mathematical meaning, scope, source provenance, and explicit author choices.
- Keep mathematical interpretation in shared Lean code; renderers choose typography and geometry.
- Support multiple Verso genres through external adapters, with no upstream modifications or copied dispatchers.
- Preserve existing AnalysisDefs and LiveVerso output capabilities using traceable regression fixtures.
- Keep the Lean-only core independent of Mathlib, Verso, Python, and editor transports.

See [work log](docs/WORKLOG.md) for progress. The final specification and installation instructions will replace this initial scaffold.
