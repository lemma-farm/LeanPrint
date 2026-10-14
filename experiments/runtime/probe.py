"""Small, read-only probe of a shared logical tree against TeX.

This deliberately consumes an existing Lean export; it is not a production
schema migration or a replacement for the Lean planner.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path


FIXTURE = Path('/home/jaume/Projects/AnalysisDefs/output/pdf/coarse-de-giorgi.json')
TARGET = 'AnalysisDefs.Analysis.HasWeakDerivativeArrayOn'


def tex(value):
    return value['tex'] if isinstance(value, dict) else value


def escape(value):
    return ''.join({'\\': r'\textbackslash{}', '{': r'\{', '}': r'\}',
                    '&': r'\&', '%': r'\%', '$': r'\$', '#': r'\#',
                    '_': r'\_', '^': r'\^{}', '~': r'\~{}'}.get(c, c)
                   for c in value)


def render_node(node):
    """Read only explicit node tags and printed leaves; never inspect Expr.fn."""
    kind = node['kind']
    if kind == 'formula':
        return '\\[\n' + tex(node['expr']) + '\n\\]\n'
    if kind == 'scope':
        bindings = []
        for b in node['bindings']:
            bindings.append(tex(b['type']) if node['assumptions'] else tex(b['bindingTex']))
        intro = ('\\textbf{' + escape(node['label']) + '} $'
                 + r',\quad '.join(bindings) + '$')
        return intro + '\n\\begin{quote}\n' + render_node(node['body']) + '\\end{quote}\n'
    if kind == 'group':
        label = '\\textit{' + escape(node['label']) + '}\n' if node['label'] else ''
        return (label + '\\begin{enumerate}\n'
                + ''.join('\\item\n' + render_node(child) for child in node['children'])
                + '\\end{enumerate}\n')
    if kind == 'let':
        entries = [tex(b['nameTex']) + ' := ' + tex(b['value'])
                   for b in node['bindings'] if not b.get('isProp')]
        return ('\\textbf{Let} $' + r',\quad '.join(entries) + '$\n' if entries else '') + render_node(node['body'])
    raise ValueError(f'unsupported logical node {kind}')


def make_probe(data):
    declaration = next(d for d in data['declarations'] if d['name'] == TARGET)
    body = declaration['definition']['body']['logical']
    if body['kind'] != 'group' or len(body['children']) != 3:
        raise ValueError('The real legacy fixture changed its expected top-level branches')
    return {
        'probeSchema': 1,
        'assets': {
            'texPreamble': data['preamble'],
            'htmlMacros': declaration['htmlMacros'],
            'glyphs': data['glyphs'],
        },
        'declaration': {
            'id': declaration['name'], 'title': declaration['title'],
            'kind': declaration['kind'], 'body': body,
        },
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--fixture', type=Path, default=FIXTURE)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    probe = make_probe(json.loads(args.fixture.read_text()))
    (args.out / 'plan.json').write_text(json.dumps(probe, ensure_ascii=False, indent=2) + '\n')
    d = probe['declaration']
    rendered = (r'\documentclass{article}' + '\n'
                + r'\usepackage{amsmath,amssymb}' + '\n'
                + probe['assets']['texPreamble'] + '\n'
                + r'\begin{document}' + '\n'
                + r'\section*{' + escape(d['title']) + '}\n'
                + render_node(d['body']) + r'\end{document}' + '\n')
    (args.out / 'probe.tex').write_text(rendered)


if __name__ == '__main__':
    main()
