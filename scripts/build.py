#!/usr/bin/env python3
"""Compile this repository against existing dependency artifacts, without modifying them.

This is the migration/test harness. The core also builds normally with `lake build`.
Only source modules owned by this repository are compiled here. External Mathlib
and Verso packages must already be built with the pinned Lean toolchain.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import migration_sources

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / '.local/build/lib/lean'
SOURCE_ROOTS = [migration_sources.OUTPUT_ROOT, ROOT, ROOT / 'vendor', ROOT / 'packages/mathlib',
                ROOT / 'tests/support/analysisdefs', ROOT / 'packages/verso', ROOT / 'packages/slides',
                ROOT / 'packages/verso/tests',
                ROOT / 'packages/proofwidgets',
                ROOT / 'tests/corpus/projects/analysisdefs']


def imports(path: Path) -> list[str]:
    return [module for line in re.findall(
        r'^(?:(?:public|meta)\s+)*import\s+([\w. ]+)', path.read_text(), re.M)
            for module in line.split()]


def external_paths() -> list[Path]:
    projects = [ROOT, *sorted((ROOT / 'packages').iterdir()),
                *sorted((ROOT / 'examples').iterdir())]
    projects.extend(Path(value) for key in ('LEANPRINT_MATHLIB_PROJECT', 'LEANPRINT_VERSO_PROJECT')
                    if (value := os.environ.get(key)))
    pinned = (ROOT / 'lean-toolchain').read_text().strip()
    result: list[Path] = []
    seen: set[Path] = set()
    owned = {ROOT.resolve(), *(base.resolve() for base in SOURCE_ROOTS)}
    for project in projects:
        packages = project / '.lake/packages'
        if not packages.is_dir():
            continue
        toolchain = project / 'lean-toolchain'
        if toolchain.is_file() and toolchain.read_text().strip() != pinned:
            raise RuntimeError(f'Incompatible toolchain in {project}; expected {pinned}')
        # Never load the source project's own artifacts or a dependency alias
        # of an owned package: either could conceal a missing owned module.
        for package in sorted(packages.iterdir()):
            if package.resolve() in owned:
                continue
            lib = package / '.lake/build/lib/lean'
            resolved = lib.resolve()
            if lib.is_dir() and resolved not in seen:
                seen.add(resolved)
                result.append(lib)
    return result


def environment() -> dict[str, str]:
    env = os.environ.copy()
    extra = os.environ.get('LEANPRINT_EXTRA_LEAN_PATH', '')
    env['LEAN_PATH'] = os.pathsep.join([str(BUILD), *map(str, external_paths()), *([extra] if extra else [])])
    return env


def source_for(module: str, roots: list[Path] | None = None) -> Path | None:
    migrated = migration_sources.source_for(module)
    if migrated is not None:
        return migrated
    rel = Path(*module.split('.')).with_suffix('.lean')
    return next((base / rel for base in (SOURCE_ROOTS if roots is None else roots) if (base / rel).is_file()), None)


class Builder:
    def __init__(self, *, source_roots: list[Path] | None = None,
                 build_dir: Path = BUILD) -> None:
        self.source_roots = SOURCE_ROOTS if source_roots is None else source_roots
        self.build_dir = build_dir
        self.env = environment()
        if build_dir != BUILD:
            self.env['LEAN_PATH'] = str(build_dir) + os.pathsep + self.env['LEAN_PATH']
        self.done: dict[str, str] = {}
        self.active: set[str] = set()
        self.results: list[dict] = []

    def module(self, module: str) -> str:
        if module in self.done:
            return self.done[module]
        source = source_for(module, self.source_roots)
        if source is None:
            for base in self.env['LEAN_PATH'].split(os.pathsep):
                if Path(base).resolve() == self.build_dir.resolve():
                    continue
                path = Path(base) / Path(*module.split('.')).with_suffix('.olean')
                if path.is_file():
                    stat = path.stat()
                    return f'{path}:{stat.st_size}:{stat.st_mtime_ns}'
            # Lean's own modules are resolved by the pinned toolchain.
            if module.split('.')[0] in {'Lean', 'Init', 'Std', 'Lake'}:
                return (ROOT / 'lean-toolchain').read_text().strip()
            raise RuntimeError(f'Missing source/dependency module: {module}')
        if module in self.active:
            raise RuntimeError(f'Import cycle at {module}')
        self.active.add(module)
        try:
            deps = [self.module(dep) for dep in imports(source)]
            resources = b''.join((source.parent / name).read_bytes() for name in
                                re.findall(r'include_str\s+"([^"\n]+)"', source.read_text()))
            digest = hashlib.sha256(source.read_bytes() + resources + Path(__file__).read_bytes() + '\n'.join(deps).encode() +
                                    (ROOT / 'lean-toolchain').read_bytes()).hexdigest()
            output = self.build_dir / Path(*module.split('.')).with_suffix('.olean')
            stamp = output.with_suffix('.sha256')
            if not (output.exists() and stamp.exists() and stamp.read_text() == digest):
                output.parent.mkdir(parents=True, exist_ok=True)
                start = time.monotonic()
                source_root = max((base for base in self.source_roots if source.is_relative_to(base)),
                                  key=lambda base: len(base.parts))
                command = ['lean', '-R', str(source_root), '-o', str(output), str(source)]
                result = subprocess.run(command, cwd=ROOT, env=self.env, text=True,
                                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                self.results.append({'module': module, 'seconds': time.monotonic() - start,
                                     'returncode': result.returncode, 'command': command})
                print(f'{module}: {self.results[-1]["seconds"]:.2f}s', flush=True)
                if result.stdout:
                    print(result.stdout, end='', flush=True)
                if result.returncode:
                    raise RuntimeError(f'Compilation failed: {module}')
                stamp.write_text(digest)
            self.done[module] = digest
            return digest
        finally:
            self.active.remove(module)

    def run_file(self, source: Path, args: list[str], run: bool = False) -> int:
        source = migration_sources.path_for_source(source)
        for module in imports(source):
            self.module(module)
        command = ['lean', *(['--run'] if run else []), str(source), *args]
        return subprocess.run(command, cwd=ROOT, env=self.env).returncode


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('targets', nargs='*')
    parser.add_argument('--run', action='store_true')
    parser.add_argument('--env', action='store_true', help='Print dependency environment as JSON')
    parser.add_argument('--report', type=Path)
    options, remaining = parser.parse_known_args()
    builder = Builder()
    if options.env:
        print(json.dumps({'LEAN_PATH': builder.env['LEAN_PATH']}))
        return 0
    try:
        for target in options.targets:
            path = Path(target)
            if path.suffix == '.lean':
                result = builder.run_file(path.resolve(), remaining, options.run)
                if result:
                    return result
            else:
                builder.module(target)
    finally:
        if options.report:
            options.report.parent.mkdir(parents=True, exist_ok=True)
            options.report.write_text(json.dumps(builder.results, indent=2) + '\n')
    return 0


if __name__ == '__main__':
    sys.exit(main())
