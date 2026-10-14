#!/usr/bin/env python3
"""Compare artifact fingerprints from two fresh-source target runs.

Reports retain the hashes, so repeat validation need not copy large plans or
dependency trees. Only byte-identical controlled artifacts count as a pass.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))
from targets import EXAMPLES, ROOT, TARGETS


ARTIFACTS = (
    'legacy.json', 'plan.json', 'document.tex', 'document.pdf', 'document.html',
    'document.tex.trace.json', 'document.html.trace.json',
)
REQUIRED_TARGETS = TARGETS | EXAMPLES
SHA256 = re.compile(r'^[0-9a-f]{64}$')


def valid_hash(value: object) -> bool:
    return isinstance(value, str) and SHA256.fullmatch(value) is not None


def source_hash(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compare(first: dict, second: dict,
            required_targets: dict[str, Path] = REQUIRED_TARGETS) -> dict:
    if not isinstance(first, dict) or not isinstance(second, dict):
        return {'schema': 1, 'status': 'fail',
                'scope': 'Two complete ten-target fresh-source executions',
                'issues': ['Both run reports must be JSON objects'], 'targets': {}}
    issues = []
    for label, run in (('first', first), ('second', second)):
        if run.get('mode') != 'fresh-source':
            issues.append(f'{label}: a fresh-source run is required')
    toolchains = [run.get('toolchain') for run in (first, second)]
    if not all(isinstance(value, str) and value.strip() for value in toolchains) or \
            toolchains[0] != toolchains[1] or \
            toolchains[0] != (ROOT / 'lean-toolchain').read_text().strip():
        issues.append('Toolchains are absent, differ, or do not match the pinned checkout')
    manifests = [run.get('corpusManifestSha256') for run in (first, second)]
    actual_manifest = source_hash(ROOT / 'tests/corpus/manifest.json')
    if not all(valid_hash(value) for value in manifests) or \
            manifests[0] != manifests[1] or manifests[0] != actual_manifest:
        issues.append('Corpus manifest hashes are absent, differ, or are stale')
    left, right = first.get('targets', {}), second.get('targets', {})
    if not isinstance(left, dict) or not isinstance(right, dict):
        left, right = left if isinstance(left, dict) else {}, right if isinstance(right, dict) else {}
        issues.append('Target inventories must be objects')
    names = set(required_targets)
    if not names:
        issues.append('Required target inventory is empty')
    if set(left) != names or set(right) != names:
        issues.append('Both fresh runs must contain exactly the ten required targets')
    targets = {}
    for name in sorted(names | set(left) | set(right)):
        a, b = left.get(name, {}), right.get(name, {})
        a, b = a if isinstance(a, dict) else {}, b if isinstance(b, dict) else {}
        errors = []
        if name not in required_targets:
            errors.append('Unexpected target outside the full release inventory')
        if a.get('status') != 'pass' or b.get('status') != 'pass':
            errors.append('Both target builds must pass')
        if a.get('error') or b.get('error'):
            errors.append('Passing target records must not retain build errors')
        if a.get('mode') != 'fresh-source' or b.get('mode') != 'fresh-source':
            errors.append('Both target records must be fresh-source executions')
        if name in required_targets:
            expected_source = required_targets[name].relative_to(ROOT).as_posix()
            actual_source_hash = source_hash(required_targets[name])
            if a.get('source') != expected_source or b.get('source') != expected_source:
                errors.append('Target source path differs from the required source')
            if not valid_hash(a.get('sourceSha256')) or \
                    a.get('sourceSha256') != b.get('sourceSha256') or \
                    a.get('sourceSha256') != actual_source_hash:
                errors.append('Source hashes differ, are absent, or are stale')
        for key, description in (
            ('commands', 'Producer commands'),
            ('sourceModuleFingerprints', 'Compiler module fingerprints'),
            ('sourceMigrations', 'Pinned migration metadata'),
            ('coverage', 'Coverage'),
            ('diagnostics', 'Diagnostics'),
        ):
            x, y = a.get(key), b.get(key)
            if key == 'commands':
                valid = isinstance(x, list) and bool(x)
            elif key == 'sourceModuleFingerprints':
                valid = (isinstance(x, dict) and bool(x) and
                         all(valid_hash(value) for value in x.values()))
            elif key == 'sourceMigrations':
                valid = isinstance(x, list)
            else:
                valid = isinstance(x, dict) and x.get('version') == 1
            if not valid or x != y:
                errors.append(f'{description} missing, malformed, or changed')
        artifacts = {}
        first_artifacts = a.get('artifacts') if isinstance(a.get('artifacts'), dict) else {}
        second_artifacts = b.get('artifacts') if isinstance(b.get('artifacts'), dict) else {}
        for artifact in ARTIFACTS:
            x, y = first_artifacts.get(artifact, {}), second_artifacts.get(artifact, {})
            x, y = x if isinstance(x, dict) else {}, y if isinstance(y, dict) else {}
            equal = (valid_hash(x.get('sha256')) and
                     isinstance(x.get('bytes'), int) and not isinstance(x.get('bytes'), bool) and
                     x['bytes'] > 0 and x == y)
            artifacts[artifact] = {'status': 'pass' if equal else 'fail',
                                   'first': x, 'second': y}
            if not equal:
                errors.append(f'{artifact}: missing or changed bytes')
        targets[name] = {'status': 'fail' if errors else 'pass',
                         'issues': errors, 'artifacts': artifacts}
    return {'schema': 1, 'status': 'fail' if issues or any(
        row['status'] != 'pass' for row in targets.values()) else 'pass',
        'scope': 'Two complete ten-target fresh-source executions; compiled imports and OS caches '
                 'may be reused. Exact controlled artifact bytes, source-module fingerprints, '
                 'migration provenance, coverage and diagnostics are compared. Build logs and '
                 'timing are excluded.',
        'issues': issues, 'targets': targets}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('first', type=Path)
    parser.add_argument('second', type=Path)
    parser.add_argument('--report', type=Path, required=True)
    args = parser.parse_args()
    try:
        first = json.loads(args.first.read_text())
        second = json.loads(args.second.read_text())
        result = compare(first, second)
    except (OSError, UnicodeDecodeError, json.JSONDecodeError, TypeError, ValueError) as exc:
        result = {'schema': 1, 'status': 'fail',
                  'scope': 'Two complete ten-target fresh-source executions',
                  'issues': [f'Cannot compare run reports: {type(exc).__name__}: {exc}'],
                  'targets': {}}
    result['runs'] = [str(args.first), str(args.second)]
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_text(json.dumps(result, indent=2) + '\n')
    print(f"Reproducibility: {result['status']} ({len(result['targets'])} targets)")
    return int(result['status'] != 'pass')


if __name__ == '__main__':
    raise SystemExit(main())
