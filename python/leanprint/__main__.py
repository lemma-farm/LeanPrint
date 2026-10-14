"""Render a canonical LeanPrint plan without reinterpreting mathematics."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def compile_pdf(tex: Path, output: Path, *, strict_layout: bool = False) -> dict:
    """Compile in a cleaned scratch directory; retain the final log for diagnosis."""
    engine = shutil.which('pdflatex')
    if engine is None:
        raise RuntimeError('PDF output requires pdflatex on PATH')
    env = os.environ.copy()
    env.update(SOURCE_DATE_EPOCH='0', FORCE_SOURCE_DATE='1')
    with tempfile.TemporaryDirectory(prefix='leanprint-pdf-') as scratch:
        for _ in range(2):
            result = subprocess.run([engine, '-interaction=nonstopmode', '-halt-on-error',
                                     '-output-directory', scratch, str(tex.resolve())],
                                    env=env, cwd=tex.parent, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            output.with_suffix('.log').write_text(result.stdout)
            if result.returncode:
                raise RuntimeError(f'TeX compilation failed; see {output.with_suffix(".log")}')
        overflows = [line for line in result.stdout.splitlines() if 'Overfull' in line]
        shutil.copyfile(Path(scratch) / (tex.stem + '.pdf'), output)
        if strict_layout and overflows:
            raise RuntimeError(f'{len(overflows)} TeX overflow warnings; see {output.with_suffix(".log")}')
    return {'engine': engine, 'overflows': overflows, 'bytes': output.stat().st_size}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command', required=True)
    render = sub.add_parser('render', help='Render schema-3 plan JSON')
    render.add_argument('plan', type=Path)
    render.add_argument('--format', choices=['tex', 'pdf', 'html'], required=True)
    render.add_argument('--output', type=Path, required=True)
    render.add_argument('--trace', type=Path)
    render.add_argument('--strict-layout', action='store_true')
    args = parser.parse_args(argv)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    try:
        plan = json.loads(args.plan.read_text())
        if plan.get('schema') != 3:
            raise ValueError('Expected canonical LeanPrint plan schema 3; migrate legacy data explicitly')
        if args.format == 'html':
            if shutil.which('node') is None:
                raise RuntimeError('HTML output requires Node 24+ on PATH')
            candidates = [Path(__file__).resolve().parents[2] / 'web/render-cli.ts',
                          Path(sys.prefix) / 'share/leanprint/web/render-cli.ts',
                          Path(__file__).resolve().parent.parent / 'share/leanprint/web/render-cli.ts']
            script = next((path for path in candidates if path.is_file()), None)
            if script is None:
                raise RuntimeError('Missing packaged HTML renderer (share/leanprint/web/render-cli.ts)')
            command = ['node', str(script), str(args.plan.resolve()), str(args.output.resolve())]
            if args.trace:
                command.append(str(args.trace.resolve()))
            subprocess.run(command, check=True)
        else:
            from .render_tex import render_tex_with_trace
            tex = args.output if args.format == 'tex' else args.output.with_suffix('.tex')
            content, trace = render_tex_with_trace(plan)
            tex.write_text(content)
            if args.trace:
                args.trace.parent.mkdir(parents=True, exist_ok=True)
                args.trace.write_text(json.dumps(trace, ensure_ascii=False, indent=2) + '\n')
            if args.format == 'pdf':
                report = compile_pdf(tex, args.output, strict_layout=args.strict_layout)
                args.output.with_suffix('.render.json').write_text(json.dumps(report, indent=2) + '\n')
        print(args.output)
        return 0
    except (ValueError, RuntimeError, OSError, subprocess.CalledProcessError) as error:
        print(f'leanprint: {error}', file=sys.stderr)
        return 1


if __name__ == '__main__':
    sys.exit(main())
