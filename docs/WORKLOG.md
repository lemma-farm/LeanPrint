# Work log

## Authorized objective

Create a separate private repository; specify and implement reusable Lean mathematical presentation with no upstream Verso modifications, multiple genre adapters, current-output parity, a regression corpus, documentation and attribution. Conduct feasibility experiments and independent Astra/Sol reviews. Mine available prior user feedback.

Repository: https://github.com/jaumededios/LeanPrint

## Source handling

AnalysisDefs and LiveVerso are concurrently edited source workspaces and remain read-only for this task. The corpus records hashes and source provenance rather than treating dirty workspaces as immutable releases. Validation reuses external dependency artifacts and never copies dependency trees.

## Decisions confirmed during implementation

- Keep mathematical interpretation and shared planning in Lean.
- Minimize runtime dependencies; Python is appropriate for experiments and test orchestration.
- Follow Verso's existing TeX generation: `Verso.Output.TeX`, native document rendering, and public genre callbacks. Keep this dependency in the optional adapter package.
- No Verso patches, copied dispatchers, or shadowed modules.
- Separate declaration identity, document occurrence identity, and mathematical fragment identity.
- Use environment-owned scoped presentation registration with declaration-time snapshots.

## Validation status

Core, profile, standalone reference-consumer and native genre experiments have produced passing focused checks. Independent reviews uncovered substantive extraction, identity, capture and live scheduling issues; repairs and their integration checks are ongoing. Partial corpus runs were invalidated by concurrent compiler changes and are not authoritative success evidence. Full current-output regeneration, production native-TeX verification and the complete acceptance matrix remain pending.

Detailed current evidence and limitations live in the experiment and review documents. Completion requires the full acceptance contract rather than the existence of a scaffold or a passing microbenchmark.
