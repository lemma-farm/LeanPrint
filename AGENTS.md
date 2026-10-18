# LeanPrint implementation rules

- This is a separate repository for the reusable mathematical presentation system.
- Do not modify AnalysisDefs, LiveVerso, or upstream Verso while working here.
- Preserve mathematical meaning, binding identity, notation scope, and literal source provenance.
- Prose may explain Lean-derived mathematics, never replace it. Prose-like notation must have its defining mathematics and notation displayed; field documentation never suppresses the field's actual condition.
- No upstream Verso modifications, shadowed modules, copied dispatchers, or backend-specific semantic inference.
- Keep Lean-only core, mathematical profiles, document adapters, and live transport independent.
- Minimize runtime dependencies. Use Lean for production compilation, planning, serialization and CLI; Python is for experiments and validation.
- Follow Verso's native TeX representation and public document/genre rendering APIs in the optional Verso package. Do not introduce a competing document framework or a root Verso dependency.
- Tests must include real legacy fixtures and independently specified expectations, not just implementation snapshots.
- Own only files assigned by the coordinating agent. Communicate interface changes before editing shared files.
- Do not copy .lake, .git, node_modules, or build output. Reuse existing compatible dependencies. Do not run concurrent Lake updates/builds against shared trees.
- For transient capacity/overload agent failures, inspect partial work and retry the same task after 30s, 60s, 120s, and 240s, up to four retries.
- Do not claim completeness while acceptance criteria are failing, skipped, or untested. Record limitations precisely.
