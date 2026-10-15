#!/usr/bin/env python3
"""Run an experiment with native core libraries and existing interpreted profiles.

First build the experiment's imports with scripts/build.py and build the core
with `lake build LeanTeX:shared LeanPrint:shared`. This runner does not build or
copy artifacts. It uses Lean's standard ModuleSetup to select matching core
OLeans and shared libraries, leaving mathematical dependencies on their usual
search path.

Examples (from the repository root):
  python3 experiments/performance/native_core.py --output output/performance-native
  LEANPRINT_PROFILE_CASE=0 LEANPRINT_PROFILE_REPEATS=1 \\
    python3 experiments/performance/native_core.py \\
    experiments/performance/ExtractionProfile.lean --output output/native-profile \\
    -Dprofiler=true -Dprofiler.threshold=1000

Environment settings such as LEANPRINT_PROFILE_CASE pass through unchanged.
Unrecognized arguments are passed to Lean before the source filename. The
optional --report writes the complete setup and selected environment for audit;
the actual temporary setup file is always removed when the process exits.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'scripts'))
import build


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('source', nargs='?', type=Path,
                        default=ROOT / 'experiments/performance/DeclarationPhases.lean')
    parser.add_argument('--output', type=Path,
                        help='Set LEANPRINT_BENCH_OUTPUT for this run')
    parser.add_argument('--report', type=Path,
                        help='Write setup, command, selected environment and process result as JSON')
    options, lean_args = parser.parse_known_args()
    source = options.source.resolve()
    if not source.is_file() or source.suffix != '.lean':
        parser.error(f'Expected an existing Lean source file: {source}')
    if any(arg == '--setup' or arg.startswith('--setup=') for arg in lean_args):
        parser.error('--setup is supplied by this runner')

    core = ROOT / '.lake/build/lib/lean'
    prefix, suffix = ('', '.dll') if sys.platform == 'win32' else \
        ('lib', '.dylib' if sys.platform == 'darwin' else '.so')
    libraries = [ROOT / f'.lake/build/lib/{prefix}leanprint_{name}{suffix}'
                 for name in ('LeanTeX', 'LeanPrint')]
    for artifact in [core / 'LeanTeX/Defs.olean', core / 'LeanPrint/Compiler.olean', *libraries]:
        if not artifact.is_file():
            parser.error(f'Missing {artifact}; run lake build LeanTeX:shared LeanPrint:shared')
    artifacts = {'.'.join(path.relative_to(core).with_suffix('').parts): [[str(path)]]
                 for path in sorted(core.rglob('*.olean'))}
    source_roots = [base for base in build.SOURCE_ROOTS if source.is_relative_to(base)]
    module_path = source.relative_to(max(source_roots, key=lambda base: len(base.parts))) \
        if source_roots else Path(source.name)
    setup = {'name': '.'.join(module_path.with_suffix('').parts), 'isModule': False,
             'options': {}, 'importArts': artifacts,
             'dynlibs': list(map(str, libraries)), 'plugins': []}
    env = build.environment()
    if options.output is not None:
        env['LEANPRINT_BENCH_OUTPUT'] = str(options.output.resolve())
    report = {'cwd': str(ROOT), 'setup': setup,
              'environment': {key: value for key, value in env.items()
                              if key == 'LEAN_PATH' or key.startswith('LEANPRINT_')}}
    with tempfile.TemporaryDirectory(prefix='leanprint-native-setup-') as temporary:
        setup_path = Path(temporary) / 'module.setup.json'
        setup_path.write_text(json.dumps(setup, indent=2) + '\n')
        command = ['lean', f'--setup={setup_path}', *lean_args, str(source)]
        report['command'] = command
        start = time.monotonic()
        result = subprocess.run(command, cwd=ROOT, env=env)
        report.update(returncode=result.returncode, processSeconds=time.monotonic() - start)
        if options.report is not None:
            options.report.parent.mkdir(parents=True, exist_ok=True)
            options.report.write_text(json.dumps(report, indent=2) + '\n')
        return result.returncode


if __name__ == '__main__':
    sys.exit(main())
