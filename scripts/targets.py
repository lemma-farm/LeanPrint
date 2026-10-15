#!/usr/bin/env python3
"""Regenerate the frozen real consumers using the new compiler and both renderers."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

from build import Builder, ROOT, source_for
import migration_sources
from validation_environment import with_optional_tex_runtime

CORPUS = ROOT / 'tests/corpus/analysisdefs'
TARGETS = {
    'ckn-expressions': CORPUS / 'examples/CKN.lean',
    'ckn-reference': CORPUS / 'examples/CKN.lean',
    'ckn-targets': CORPUS / 'targets/CKN.lean',
    'heat-targets': CORPUS / 'targets/Heat.lean',
    'kdv-targets': CORPUS / 'targets/KdV.lean',
    'coarse-de-giorgi': CORPUS / 'targets/CoarseDeGiorgi.lean',
    'coarse-de-giorgi-mathlib': CORPUS / 'targets/CoarseDeGiorgiMathlib.lean',
    'navier-stokes': CORPUS / 'targets/NavierStokes.lean',
}
EXAMPLES = {
    'coordinate-patterns': CORPUS / 'examples/Coordinates.lean',
    'render-guide': ROOT / 'tests/examples/RenderGuide.lean',
}

PRODUCTS = ('legacy.json', 'plan.json', 'presentation-policy.json', 'document.pdf', 'document.tex',
            'document.log', 'document.html', 'document.tex.trace.json',
            'document.html.trace.json')

# Publication-specific editorial choices, matching the archived pretty PDFs.
# Keep these in the host manifest: they are not mathematical printer rules.
PRESENTATION_POLICIES = {
    'ckn-expressions': {'fieldDescriptions': 'preferDescription'},
    'ckn-targets': {'fieldDescriptions': 'preferDescription'},
}


def file_digest(path: Path) -> str:
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('targets', nargs='*', metavar='TARGET')
    parser.add_argument('--export-only', action='store_true')
    parser.add_argument('--reuse-exports', action='store_true',
                        help='Replay explicit previously regenerated exports; does not certify fresh compilation')
    parser.add_argument('--strict-layout', action='store_true')
    parser.add_argument('--examples', action='store_true',
                        help='Include Coordinates and the executable RenderGuide adaptation')
    parser.add_argument('--output-root', type=Path, default=ROOT / 'output/targets',
                        help='Directory for regenerated target products; defaults to output/targets')
    parser.add_argument('--report', type=Path, default=ROOT / 'output/acceptance/targets.json')
    args = parser.parse_args()
    targets = args.targets or list(TARGETS)
    if args.examples:
        targets = list(dict.fromkeys([*targets, *EXAMPLES]))
    sources = TARGETS | EXAMPLES
    unknown = set(targets) - sources.keys()
    if unknown:
        parser.error('Unknown target(s): ' + ', '.join(sorted(unknown)))
    builder = Builder()
    executed: set[Path] = set()
    report = {'mode': 'replay' if args.reuse_exports else 'fresh-source',
              'toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
              'corpusManifestSha256': hashlib.sha256((ROOT / 'tests/corpus/manifest.json').read_bytes()).hexdigest(),
              'targets': {}}
    env = with_optional_tex_runtime(os.environ, ROOT)
    env['PYTHONPATH'] = str(ROOT / 'python')
    for key in ('TEXMFHOME', 'PATH', 'LD_LIBRARY_PATH'):
        if key in env:
            builder.env[key] = env[key]
    report_path = args.report
    report_path.parent.mkdir(parents=True, exist_ok=True)
    (ROOT / 'output/pdf').mkdir(parents=True, exist_ok=True)
    for target in targets:
        directory = args.output_root / target
        directory.mkdir(parents=True, exist_ok=True)
        for name in PRODUCTS:
            (directory / name).unlink(missing_ok=True)
        started = time.monotonic()
        record = {'status': 'running', 'source': str(sources[target].relative_to(ROOT)),
                  'sourceSha256': hashlib.sha256(sources[target].read_bytes()).hexdigest(),
                  'commands': [], 'mode': report['mode'], 'stages': {}}
        report['targets'][target] = record
        try:
            source = sources[target]
            stage_start = time.monotonic()
            if not args.reuse_exports and source not in executed:
                for name, producer in sources.items():
                    if producer == source:
                        (ROOT / 'output/pdf' / (name + '.json')).unlink(missing_ok=True)
                code = builder.run_file(source, [])
                if code:
                    raise RuntimeError(f'Lean export failed (exit {code})')
                executed.add(source)
            record['stages']['sourceExport'] = time.monotonic() - stage_start
            legacy = ROOT / 'output/pdf' / (target + '.json')
            if not legacy.is_file():
                raise RuntimeError(f'Missing regenerated export: {legacy}')
            shutil.copyfile(legacy, directory / 'legacy.json')
            stage_start = time.monotonic()
            conversion_args = [str(directory / 'legacy.json'), str(directory / 'plan.json')]
            if target in PRESENTATION_POLICIES:
                policy_path = directory / 'presentation-policy.json'
                policy_path.write_text(json.dumps(PRESENTATION_POLICIES[target]) + '\n')
                conversion_args.append(str(policy_path))
            code = builder.run_file(ROOT / 'scripts/Convert.lean', conversion_args, run=True)
            if code:
                raise RuntimeError(f'Canonical plan conversion failed (exit {code})')
            record['stages']['migrationAndPlanning'] = time.monotonic() - stage_start
            plan = json.loads((directory / 'plan.json').read_text())
            record['coverage'] = plan.get('coverage')
            record['diagnostics'] = plan.get('diagnostics')
            if not args.export_only:
                renderer_errors = []
                stage_start = time.monotonic()
                native_args = ['render', str(directory / 'plan.json'), '--format', 'pdf',
                               '--output', str(directory / 'document.pdf'),
                               '--trace', str(directory / 'document.tex.trace.json')]
                if args.strict_layout:
                    native_args.append('--strict-layout')
                record['commands'].append(['lean', '--run', 'packages/verso/Main.lean', *native_args])
                code = builder.run_file(ROOT / 'packages/verso/Main.lean', native_args, run=True)
                if code:
                    renderer_errors.append(f'Native Verso TeX/PDF rendering failed (exit {code})')
                record['stages']['nativeTeXAndPDF'] = time.monotonic() - stage_start
                stage_start = time.monotonic()
                command = ['node', str(ROOT / 'web/render-cli.ts'), str(directory / 'plan.json'),
                           str(directory / 'document.html'), str(directory / 'document.html.trace.json')]
                record['commands'].append(command)
                html_result = subprocess.run(command, cwd=ROOT, env=env, check=False)
                if html_result.returncode:
                    renderer_errors.append(f'HTML rendering failed (exit {html_result.returncode})')
                record['stages']['html'] = time.monotonic() - stage_start
                if renderer_errors:
                    raise RuntimeError('; '.join(renderer_errors))
            record['sourceModuleFingerprints'] = dict(builder.done)
            record['status'] = 'pass'
        except (RuntimeError, subprocess.CalledProcessError) as error:
            record.update(status='fail', error=str(error))
        finally:
            record['artifacts'] = {name: {'bytes': path.stat().st_size,
                                   'sha256': file_digest(path)}
                                   for name in PRODUCTS
                                   if (path := directory / name).is_file()}
            record['sourceModuleFingerprints'] = dict(builder.done)
            migrated = []
            direct_source = migration_sources.path_for_source(sources[target])
            candidates = [direct_source, *(source_for(name) for name in builder.done)]
            seen = set()
            for candidate in candidates:
                if candidate is None or candidate in seen:
                    continue
                seen.add(candidate)
                provenance = migration_sources.verify_provenance(candidate)
                if provenance is not None:
                    migrated.append(provenance)
            record['sourceMigrations'] = migrated
            record['seconds'] = time.monotonic() - started
            report_path.write_text(json.dumps(report, indent=2) + '\n')
        print(f'{target}: {record["status"]} ({record["seconds"]:.1f}s)', flush=True)
    return int(any(item['status'] != 'pass' for item in report['targets'].values()))


if __name__ == '__main__':
    sys.exit(main())
