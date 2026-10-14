"""Hash-pinned source adapters for the frozen legacy presentation corpus.

The old wrappers applied final-environment/process-global profiles to imported
selections. These adapters activate the wrapper's explicit profile before owner
selection, preserving the new declaration-time snapshot semantics. No frozen
source, mathematical declaration body, dependency tree or artifact is modified.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import tempfile

ROOT = Path(__file__).resolve().parents[1]
OUTPUT_ROOT = ROOT / '.local/migration-source'
FROZEN_ROOT = ROOT / 'tests/corpus/projects/analysisdefs'

# Changes to this inventory require deliberate review against the frozen manifest.
PINS = {
    'AnalysisDefsTargets.CKN': '76f6e243b7b0d4862baf029db3fdc233ba77edf34cbc0bc9a70004eec0f2c38d',
    'AnalysisDefsTargets.Heat': '2fc36fcda4e5fefa0e1c5c79b9042ae192d157a47f82b783d8fc2aca990b8a2b',
    'AnalysisDefsTargets.KdV': 'dcc4320a74021b48c3b5ac358f57979353dda3ea0ca8c7ef53a66c7f72759619',
    'AnalysisDefsTargets.CoarseDeGiorgi': '8f4508119df6dd58de70ae9ffc143ff30ea04987b1d7fe5e79713fc698111517',
    'AnalysisDefsTargets.CoarseDeGiorgiMathlib': '2384fb14100a3faebf87032d511d9bbf0559abaa08235d1564f44e19c48b7a21',
    'AnalysisDefsTargets.NavierStokes': 'fcec3e4b832751455f3275c8afe1d9f74fee16db181818fd8d57f47b1ccfb5ca',
}
DIRECT_KEY = 'file:tests/corpus/analysisdefs/examples/CKN.lean'
KDV_DRIVER_KEY = 'file:tests/corpus/analysisdefs/targets/KdV.lean'
SOURCE_PINS = {
    DIRECT_KEY: '7304e00dde52607b7566d9500237c29f584efb8042b45be0c543590f40736825',
    KDV_DRIVER_KEY: '0bc93b3ec671be652189e5ec87c0958d3400852f7a9a111bd245882d50d78509',
}
DIRECT_OUTPUTS = {DIRECT_KEY: 'examples/CKN.lean', KDV_DRIVER_KEY: 'targets/KdV.lean'}
OLD_KDV_ENTRY = b'''    modifyEnv fun env => LeanPrint.entries.addEntry env {
      name, title, sectionTitle,
      notations := LeanPrint.notationRules.getState env,
      overrides := LeanPrint.presentationOverrides.getState env }
'''
NEW_KDV_ENTRY = '''    let entry := LeanPrint.captureEntry (← getEnv) name title sectionTitle
    modifyEnv fun env => LeanPrint.entries.addEntry env entry
'''.encode()

OLD_HOOK = b'''-- Expand the copied localization predicate into its compact-set quantifiers.
-- This mirrors the shared AnalysisDefs presentation rule for the standalone copy.
initialize LeanPrint.structuralExpansion.set (some fun e => do
  let e := e.headBeta
  unless e.getAppFn.isConstOf ``AnalysisDefsTargets.CoarseDeGiorgiMathlib.OnCompacts do
    return none
  let some body \xe2\x86\x90 Lean.Meta.unfoldDefinition? e (ignoreTransparency := true) | return none
  return some (\xe2\x86\x90 Lean.Core.betaReduce body))
'''
ANCHOR = '  ∀ K : Set X, IsCompact K → K ⊆ Ω → P a K\n'.encode()
NEW_HOOK = '''
-- Migration: register the copied predicate's rule before dependent selections.
@[print_structural_expansion]
def leanPrintOnCompactsExpansion : LeanPrint.StructuralExpansionCallback := fun e => do
  let e := e.headBeta
  unless e.getAppFn.isConstOf ``AnalysisDefsTargets.CoarseDeGiorgiMathlib.OnCompacts do
    return none
  let some body ← Lean.Meta.unfoldDefinition? e (ignoreTransparency := true) | return none
  return some (← Lean.Core.betaReduce body)
'''.encode()


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _unique(data: bytes, needle: bytes) -> int:
    if data.count(needle) != 1:
        raise ValueError('Pinned migration anchor is missing or ambiguous')
    return data.index(needle)


def transform(module: str, data: bytes) -> tuple[bytes, list[dict], list[dict]]:
    """Pure allowlisted edit; offsets and mapping are UTF-8 byte positions."""
    if module not in (PINS | SOURCE_PINS) or digest(data) != (PINS | SOURCE_PINS)[module]:
        raise ValueError(f'Frozen source hash mismatch or unsupported migration: {module}')
    edits: list[tuple[int, int, bytes, str]] = []
    if module == DIRECT_KEY:
        selection = 'tex "Navier–Stokes data", '.encode()
        start = _unique(data, selection)
        edits.append((start, start + len(selection), b'', 'delay-owner-selection-until-projection-annotation'))
        marker = b'attribute [tex_name "D_xu"] NSEData.Dxu\n'
        at = _unique(data, marker) + len(marker)
        command = 'attribute [tex "Navier–Stokes data"] NSEData\n'.encode()
        edits.append((at, at, command, 'select-after-projection-annotation'))
    elif module == KDV_DRIVER_KEY:
        start = _unique(data, OLD_KDV_ENTRY)
        edits.append((start, start + len(OLD_KDV_ENTRY), NEW_KDV_ENTRY,
                      'capture-complete-presentation-snapshot-for-manual-selection'))
    elif module == 'AnalysisDefsTargets.CoarseDeGiorgiMathlib':
        start = _unique(data, OLD_HOOK)
        edits.append((start, start + len(OLD_HOOK), b'', 'remove-process-global-late-hook'))
        at = _unique(data, ANCHOR) + len(ANCHOR)
        edits.append((at, at, NEW_HOOK, 'register-typed-hook-before-dependent-selections'))
    else:
        marker = b'import LeanPrint.Export\n'
        at = _unique(data, marker) + len(marker)
        edits.append((at, at, b'import Math\n', 'activate-wrapper-profile-before-owner-selection'))
    if module == 'AnalysisDefsTargets.CKN':
        selection = b'tex "Suitable weak solutions", '
        start = _unique(data, selection)
        edits.append((start, start + len(selection), b'', 'delay-suitable-solution-selection-until-receiver-annotation'))
        marker = b'attribute [tex_name "data"] SuitableWeakSolution.toNSEData\n'
        at = _unique(data, marker) + len(marker)
        command = b'attribute [tex "Suitable weak solutions"] SuitableWeakSolution\n'
        edits.append((at, at, command, 'select-suitable-solution-after-receiver-annotation'))
    output = bytearray()
    mapping = []
    records = []
    cursor = 0
    for start, end, replacement, reason in sorted(edits):
        if start < cursor:
            raise ValueError('Overlapping migration edits')
        if start > cursor:
            offset = len(output)
            output.extend(data[cursor:start])
            mapping.append({'generatedStartByte': offset, 'generatedEndByte': len(output),
                            'originalStartByte': cursor, 'originalEndByte': start})
        offset = len(output)
        output.extend(replacement)
        records.append({'kind': reason, 'originalStartByte': start, 'originalEndByte': end,
                        'generatedStartByte': offset, 'generatedEndByte': len(output),
                        'replacement': replacement.decode()})
        cursor = end
    if cursor < len(data):
        offset = len(output)
        output.extend(data[cursor:])
        mapping.append({'generatedStartByte': offset, 'generatedEndByte': len(output),
                        'originalStartByte': cursor, 'originalEndByte': len(data)})
    return bytes(output), mapping, records


def _write(path: Path, data: bytes) -> None:
    if path.is_file() and path.read_bytes() == data:
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = None
    try:
        with tempfile.NamedTemporaryFile(dir=path.parent, prefix=path.name + '.', delete=False) as stream:
            temporary = Path(stream.name)
            stream.write(data)
        os.replace(temporary, path)
    finally:
        if temporary is not None:
            temporary.unlink(missing_ok=True)


def _expected(key: str, original: Path, target: Path) -> tuple[bytes, dict]:
    manifest = json.loads((ROOT / 'tests/corpus/manifest.json').read_text())
    entries = [e for e in manifest['sourceFiles'] if e['corpusPath'] == str(original.relative_to(ROOT))]
    if len(entries) != 1 or entries[0]['sha256'] != (PINS | SOURCE_PINS)[key]:
        raise ValueError(f'Migration pin disagrees with frozen manifest: {key}')
    data = original.read_bytes()
    generated, mapping, edits = transform(key, data)
    metadata = {'version': 1, 'module': key if key in PINS else None,
                'original': str(original.relative_to(ROOT)), 'originalSha256': digest(data),
                'generated': str(target.relative_to(ROOT)), 'generatedSha256': digest(generated),
                'generatorSha256': digest(Path(__file__).read_bytes()),
                'sourceIdentity': 'generated migration source; unchanged ranges map to frozen original',
                'unchangedRanges': mapping, 'edits': edits}
    return generated, metadata


def _generate(key: str, original: Path, target: Path) -> Path:
    generated, metadata = _expected(key, original, target)
    _write(target, generated)
    _write(target.with_suffix('.provenance.json'), (json.dumps(metadata, indent=2) + '\n').encode())
    return target


def source_for(module: str) -> Path | None:
    """Verified owner overlay, or None. Include OUTPUT_ROOT in builder -R roots."""
    if module not in PINS:
        return None
    relative = Path(*module.split('.')).with_suffix('.lean')
    return _generate(module, FROZEN_ROOT / relative, OUTPUT_ROOT / relative)


def path_for_source(source: Path) -> Path:
    """Adapt a pinned direct-entry source; return other resolved paths unchanged."""
    source = source.resolve()
    for key, relative in DIRECT_OUTPUTS.items():
        original = ROOT / key.removeprefix('file:')
        if source == original:
            return _generate(key, original, OUTPUT_ROOT / relative)
    return source


def verify_provenance(source: Path) -> dict | None:
    """Read-only verification. None for non-overlays; ValueError for tampering.

    Mixed spans spanning unchanged bytes and edits are valid generated source,
    but must not be represented as a single unchanged frozen-original span.
    """
    source = source.resolve()
    if not source.is_relative_to(OUTPUT_ROOT):
        return None
    candidates = [(name, FROZEN_ROOT / Path(*name.split('.')).with_suffix('.lean'),
                   OUTPUT_ROOT / Path(*name.split('.')).with_suffix('.lean')) for name in PINS]
    candidates.extend((key, ROOT / key.removeprefix('file:'), OUTPUT_ROOT / relative)
                      for key, relative in DIRECT_OUTPUTS.items())
    for key, original, target in candidates:
        if source != target:
            continue
        try:
            generated, expected = _expected(key, original, target)
            if source.read_bytes() != generated:
                raise ValueError(f'Generated migration source was modified: {source}')
            metadata = json.loads(source.with_suffix('.provenance.json').read_text())
            if metadata != expected:
                raise ValueError(f'Migration provenance is stale or modified: {source}')
            return metadata
        except (OSError, json.JSONDecodeError) as error:
            raise ValueError(f'Missing or invalid migration provenance: {source}') from error
    raise ValueError(f'Unrecognized migration source: {source}')


if __name__ == '__main__':
    for name in PINS:
        print(source_for(name))
    for key in DIRECT_OUTPUTS:
        print(path_for_source(ROOT / key.removeprefix('file:')))
