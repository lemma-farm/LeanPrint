#!/usr/bin/env python3
"""Record honest process timings for a named validation stage.

Each repetition starts a new process; this does not clear OS/dependency caches
or imply a cold Lean build. The caller must identify the measured cache scope.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import time


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stage', required=True)
    parser.add_argument('--cache-scope', required=True)
    parser.add_argument('--repeat', type=int, default=5)
    parser.add_argument('--input', type=Path, action='append', default=[])
    parser.add_argument('--report', type=Path, required=True)
    parser.add_argument('command', nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command[1:] if args.command[:1] == ['--'] else args.command
    if not command or args.repeat < 1:
        parser.error('A command and a positive repetition count are required')
    args.report.parent.mkdir(parents=True, exist_ok=True)
    inputs = [{'path': str(p.resolve()), 'bytes': p.stat().st_size,
               'sha256': hashlib.sha256(p.read_bytes()).hexdigest()} for p in args.input]
    report = {'stage': args.stage, 'cacheScope': args.cache_scope, 'command': command,
              'cwd': os.getcwd(), 'platform': platform.platform(),
              'inputs': inputs, 'samples': [],
              'limitations': 'Process wall time only. No claim of browser paint time or uncached dependencies.'}
    for index in range(args.repeat):
        start = time.perf_counter()
        result = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        duration = time.perf_counter() - start
        log = args.report.with_name(args.report.stem + f'-{index + 1}.log')
        log.write_bytes(result.stdout)
        report['samples'].append({'seconds': duration, 'exitCode': result.returncode,
                                  'log': str(log.resolve())})
        successful = [sample['seconds'] for sample in report['samples'] if sample['exitCode'] == 0]
        report['successful'] = len(successful)
        report['failed'] = len(report['samples']) - len(successful)
        if successful:
            report['seconds'] = {'min': min(successful), 'median': statistics.median(successful),
                                 'max': max(successful)}
        args.report.write_text(json.dumps(report, indent=2) + '\n')
        print(f'{args.stage} {index + 1}/{args.repeat}: {duration:.3f}s, exit {result.returncode}', flush=True)
    return int(report['failed'] != 0)


if __name__ == '__main__':
    raise SystemExit(main())
