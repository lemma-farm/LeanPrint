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

from build import Builder, ROOT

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


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('targets', nargs='*', metavar='TARGET')
    parser.add_argument('--export-only', action='store_true')
    parser.add_argument('--reuse-exports', action='store_true',
                        help='Replay explicit previously regenerated exports; does not certify fresh compilation')
    parser.add_argument('--strict-layout', action='store_true')
    args = parser.parse_args()
    targets = args.targets or list(TARGETS)
    unknown = set(targets) - TARGETS.keys()
    if unknown:
        parser.error('Unknown target(s): ' + ', '.join(sorted(unknown)))
    builder = Builder()
    executed: set[Path] = set()
    report = {'mode': 'replay' if args.reuse_exports else 'fresh-source',
              'toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
              'corpusManifestSha256': hashlib.sha256((ROOT / 'tests/corpus/manifest.json').read_bytes()).hexdigest(),
              'targets': {}}
    env = os.environ.copy()
    env['PYTHONPATH'] = str(ROOT / 'python')
    # Optional task-local validation installation. Production users provide a
    # normal TeX installation; the native renderer has no checkout-path logic.
    tex_runtime = ROOT / '.local/tex-runtime'
    if tex_runtime.is_dir():
        env.setdefault('TEXMFHOME', str(tex_runtime / 'usr/share/texlive/texmf-dist'))
        env['PATH'] = str(tex_runtime / 'usr/bin') + os.pathsep + env.get('PATH', '')
        local_libraries = [tex_runtime / 'usr/lib/x86_64-linux-gnu',
                           ROOT / '.local/browser-libs/usr/lib/x86_64-linux-gnu']
        env['LD_LIBRARY_PATH'] = os.pathsep.join([str(p) for p in local_libraries if p.is_dir()] +
                                               [env.get('LD_LIBRARY_PATH', '')])
        for key in ('TEXMFHOME', 'PATH', 'LD_LIBRARY_PATH'):
            builder.env[key] = env[key]
    report_path = ROOT / 'output/acceptance/targets.json'
    report_path.parent.mkdir(parents=True, exist_ok=True)
    (ROOT / 'output/pdf').mkdir(parents=True, exist_ok=True)
    for target in targets:
        directory = ROOT / 'output/targets' / target
        directory.mkdir(parents=True, exist_ok=True)
        started = time.monotonic()
        record = {'status': 'running', 'source': str(TARGETS[target].relative_to(ROOT)),
                  'sourceSha256': hashlib.sha256(TARGETS[target].read_bytes()).hexdigest(),
                  'commands': [], 'mode': report['mode'], 'stages': {}}
        report['targets'][target] = record
        try:
            source = TARGETS[target]
            stage_start = time.monotonic()
            if not args.reuse_exports and source not in executed:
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
            code = builder.run_file(ROOT / 'scripts/Convert.lean',
                                    [str(directory / 'legacy.json'), str(directory / 'plan.json')], run=True)
            if code:
                raise RuntimeError(f'Canonical plan conversion failed (exit {code})')
            record['stages']['migrationAndPlanning'] = time.monotonic() - stage_start
            plan = json.loads((directory / 'plan.json').read_text())
            record['coverage'] = plan.get('coverage')
            record['diagnostics'] = plan.get('diagnostics')
            if not args.export_only:
                stage_start = time.monotonic()
                native_args = ['render', str(directory / 'plan.json'), '--format', 'pdf',
                               '--output', str(directory / 'document.pdf'),
                               '--trace', str(directory / 'document.tex.trace.json')]
                if args.strict_layout:
                    native_args.append('--strict-layout')
                record['commands'].append(['lean', '--run', 'packages/verso/Main.lean', *native_args])
                code = builder.run_file(ROOT / 'packages/verso/Main.lean', native_args, run=True)
                if code:
                    raise RuntimeError(f'Native Verso TeX/PDF rendering failed (exit {code})')
                record['stages']['nativeTeXAndPDF'] = time.monotonic() - stage_start
                stage_start = time.monotonic()
                command = ['node', str(ROOT / 'web/render-cli.ts'), str(directory / 'plan.json'),
                           str(directory / 'document.html'), str(directory / 'document.html.trace.json')]
                record['commands'].append(command)
                subprocess.run(command, cwd=ROOT, env=env, check=True)
                record['stages']['html'] = time.monotonic() - stage_start
            record['artifacts'] = {path.name: {'bytes': path.stat().st_size,
                                   'sha256': hashlib.sha256(path.read_bytes()).hexdigest()}
                                   for path in sorted(directory.iterdir()) if path.is_file()}
            record['sourceModuleFingerprints'] = dict(builder.done)
            record['status'] = 'pass'
        except (RuntimeError, subprocess.CalledProcessError) as error:
            record.update(status='fail', error=str(error))
        finally:
            record['seconds'] = time.monotonic() - started
            report_path.write_text(json.dumps(report, indent=2) + '\n')
        print(f'{target}: {record["status"]} ({record["seconds"]:.1f}s)', flush=True)
    return int(any(item['status'] != 'pass' for item in report['targets'].values()))


if __name__ == '__main__':
    sys.exit(main())
