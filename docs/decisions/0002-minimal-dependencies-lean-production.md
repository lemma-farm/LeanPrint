# ADR 0002: Minimal dependencies and Verso-native TeX production

Status: accepted user constraint, 14 October 2026.

## Context

The first implementation used Python for a standalone emitter/CLI while Lean owned mathematical extraction/planning. The user clarified that incidental dependencies should be kept to an absolute minimum: Python is acceptable for interim work/testing, but constructions should use Lean whenever reasonable.

## Decision

Implement production core, compiler, planner, serialization and CLI in Lean. The user explicitly selected Verso’s native TeX pipeline: implement emission in the optional Verso package using `Verso.Output.TeX` and `Doc.TeX`/Manual public callbacks, then invoke an external TeX engine for PDF. Keep the core Lean-only and do not build a duplicate standalone TeX document framework. Keep the browser renderer in its JavaScript/TypeScript host with KaTeX. Mathematical profiles and Verso/ProofWidgets integrations are optional dependencies. Python remains an independent reference renderer, test/migration harness and optional development tool, not an installation prerequisite for production mathematical export or PDF preparation.

Do not add a frontend framework, another mathematical-language/document toolchain or a Python PDF engine merely to reuse an interesting project. Justify each added production dependency against an actual missing capability. Preserve necessary TeX package/font declarations as explicit output assets.

## Consequences and validation

The native CLI and optional Verso TeX adapter must have help/error/installation and full-output tests using a clean pinned Verso checkout. Compare native emitted TeX and consumed semantic traces against independent expectations and the optional Python oracle. Passing Python tests cannot stand in for native implementation. Existing Python commands remain useful test orchestration but must be documented as such. The native production migration is incomplete until these gates pass; this ADR changes the implementation direction without reducing required output parity.

See [specification](../SPECIFICATION.md) and acceptance A14/A22 in [the matrix](../ACCEPTANCE.md).
