"""TeX projection of a LeanPrint schema-3 plan.

All mathematical grouping, labels, order and displayed leaves come from the
plan. Width, pagination and typography are the only backend decisions here.
"""
from __future__ import annotations

import hashlib
import re
from typing import Any


class RenderError(ValueError):
    pass


def _same_json(left: Any, right: Any) -> bool:
    """Compare JSON values without Python's bool == int shortcut."""
    if type(left) is not type(right):
        return False
    if isinstance(left, dict):
        return left.keys() == right.keys() and all(
            _same_json(value, right[key]) for key, value in left.items())
    if isinstance(left, list):
        return len(left) == len(right) and all(
            _same_json(a, b) for a, b in zip(left, right))
    return left == right


def declarations_of(plan: dict[str, Any]) -> list[dict[str, Any]]:
    """Index existing block declaration objects without cloning or replanning.

    Contract v1 carries a redundant flat index and must prove exact value
    consistency. Later contracts have only the canonical ordered block tree.
    """
    if plan.get('schema') != 3:
        raise RenderError('Expected LeanPrint plan schema 3')
    if type(plan.get('contractVersion')) is not int or plan['contractVersion'] not in (1, 2, 3, 4, 5, 6):
        raise RenderError('Unsupported LeanPrint plan contract version')
    if not isinstance(plan.get('blocks'), list):
        raise RenderError('Plan blocks must be an array')
    declarations: list[dict[str, Any]] = []

    def visit(blocks: list[dict[str, Any]]) -> None:
        for block in blocks:
            kind = block.get('kind')
            if kind == 'declaration':
                declarations.append(block['value'])
            elif kind == 'attachedDeclarations':
                if plan['contractVersion'] < 5:
                    raise RenderError('Attached declarations require contract version 5')
                declarations.append(block['owner'])
                declarations.extend(item['declaration'] for item in block['attachments'])
            elif kind in ('section', 'inclusion', 'editorialGroup'):
                if not isinstance(block.get('children'), list):
                    raise RenderError('Nested block children must be an array')
                visit(block['children'])

    visit(plan['blocks'])
    if plan['contractVersion'] == 1:
        if not isinstance(plan.get('declarations'), list) or not _same_json(plan['declarations'], declarations):
            raise RenderError('Flat declaration index contradicts ordered blocks')
    elif 'declarations' in plan:
        raise RenderError('Later contracts must not serialize a duplicate declaration index')

    def comprehension(value: Any) -> bool:
        if isinstance(value, list):
            return any(comprehension(item) for item in value)
        if not isinstance(value, dict):
            return False
        header = value.get('header')
        return (isinstance(header, dict) and header.get('kind') == 'comprehension'
                or any(comprehension(item) for key, item in value.items()
                       if key not in ('evidence', 'sources')))

    for declaration in declarations:
        if plan['contractVersion'] >= 3:
            _introduction(declaration, plan['contractVersion'])
        elif 'introduction' in declaration:
            raise RenderError('Declaration introduction requires contract version 3')
        fields = declaration['fields'] + [field for parent in declaration['parents']
                                          for field in parent['fields']]
        for field in fields:
            if plan['contractVersion'] >= 3:
                _field_presentation(field, plan['contractVersion'])
            elif 'presentation' in field:
                raise RenderError('Field presentation requires contract version 3')
        evidence = declaration.get('logicalEvidence', {})
        if plan['contractVersion'] < 6 and comprehension(evidence):
            raise RenderError('Comprehensions require contract version 6')
        for i, parent in enumerate(declaration['parents']):
            originals = evidence.get('parents', [])
            original = originals[i] if i < len(originals) else {}
            if 'receiver' not in parent and 'receiver' not in original:
                continue
            if plan['contractVersion'] < 6:
                raise RenderError('Parent receiver aliases require contract version 6')
            if not isinstance(parent.get('receiver'), dict) or not isinstance(original.get('receiver'), dict):
                raise RenderError('Parent receiver aliases require matching formulas, not null')
            shown = {key: value for key, value in parent['receiver'].items() if key != 'nodeKey'}
            if not _same_json(shown, original['receiver']):
                raise RenderError('Parent receiver contradicts retained evidence')
    return declarations


def _introduction(declaration: dict[str, Any], version: int) -> dict[str, Any]:
    """Read editorial choices; historical packets retain historical choices."""
    if version < 3:
        label = declaration.get('definitionLabel', '') if declaration['kind'] == 'definition' else ''
        return {'signature': declaration.get('signature'),
                'lead': declaration.get('lhs') if label else None, 'label': label}
    value = declaration.get('introduction')
    if (not isinstance(value, dict) or set(value) != {'signature', 'lead', 'label'}
            or not isinstance(value['label'], str)
            or any(value[key] is not None and not isinstance(value[key], dict)
                   for key in ('signature', 'lead'))):
        raise RenderError('Invalid or missing declaration introduction')
    return value


def _field_presentation(field: dict[str, Any], version: int) -> dict[str, str]:
    if version < 3:
        return {'caption': field['name'], 'description': field['doc']}
    value = field.get('presentation')
    if (not isinstance(value, dict) or set(value) != {'caption', 'description'}
            or not all(isinstance(item, str) for item in value.values())):
        raise RenderError('Invalid or missing field presentation')
    return value


def _text(value: str, glyphs: dict[str, str] | None = None) -> str:
    escapes = {'\\': r'\textbackslash{}', '&': r'\&', '%': r'\%', '$': r'\$',
               '#': r'\#', '_': r'\_', '{': r'\{', '}': r'\}',
               '~': r'\textasciitilde{}', '^': r'\textasciicircum{}'}
    return ''.join((glyphs or {}).get(c, escapes.get(c, c)) for c in value)


def _formula(value: Any) -> str:
    if isinstance(value, str):
        tex = value
    elif isinstance(value, dict):
        tex = value.get('tex')
    else:
        tex = None
    if not isinstance(tex, str) or not tex:
        raise RenderError('Missing mathematical TeX leaf')
    return tex


def _record(trace: list[dict[str, Any]] | None, event: dict[str, Any]) -> None:
    if trace is not None:
        trace.append(event)


def _equation_trace(value: Any) -> dict[str, Any] | None:
    parts = value.get('equation') if isinstance(value, dict) else None
    if not isinstance(parts, dict):
        return None
    return {'lhs': {'tex': parts['lhs'].get('tex', ''), 'leanFallback': parts['lhs'].get('leanFallback')},
            'rhs': {'tex': parts['rhs'].get('tex', ''), 'leanFallback': parts['rhs'].get('leanFallback')}}


def _part(value: dict[str, Any], glyphs: dict[str, str] | None) -> str:
    fallback = value.get('leanFallback')
    if isinstance(fallback, str):
        return r'\texttt{' + _text(fallback, glyphs) + '}'
    return r'\(' + _formula(value) + r'\)'


def _inline(value: Any, trace: list[dict[str, Any]] | None = None, path: str = '',
            glyphs: dict[str, str] | None = None) -> str:
    fallback = isinstance(value, dict) and isinstance(value.get('leanFallback'), str)
    tex = value.get('tex', '') if fallback or _equation_trace(value) else _formula(value)
    event = {'kind': 'formula', 'path': path, 'tex': tex,
             'leanFallback': value.get('leanFallback') if isinstance(value, dict) else None}
    if _equation_trace(value):
        event['equation'] = _equation_trace(value)
    _record(trace, event)
    if isinstance(value, dict) and isinstance(value.get('equation'), dict):
        parts = value['equation']
        return _part(parts['lhs'], glyphs) + r'\(\mathrel{:=}\)' + _part(parts['rhs'], glyphs)
    if fallback:
        return r'\texttt{' + _text(value['leanFallback'], glyphs) + '}'
    return r'\(' + _formula(value) + r'\)'


def _display(value: Any, trace: list[dict[str, Any]] | None = None, path: str = '',
             glyphs: dict[str, str] | None = None) -> str:
    fallback = isinstance(value, dict) and isinstance(value.get('leanFallback'), str)
    tex = value.get('tex', '') if fallback or _equation_trace(value) else _formula(value)
    event = {'kind': 'formula', 'path': path, 'tex': tex,
             'leanFallback': value.get('leanFallback') if isinstance(value, dict) else None}
    if _equation_trace(value):
        event['equation'] = _equation_trace(value)
    _record(trace, event)
    if isinstance(value, dict) and isinstance(value.get('equation'), dict):
        parts = value['equation']
        return _row('', _part(parts['lhs'], glyphs) + r'\(\mathrel{:=}\)' +
                    _part(parts['rhs'], glyphs), glyphs or {})
    if fallback:
        return r'\PrintRow{}{' + _inline(value, glyphs=glyphs) + '}\n'
    return r'\PrintDisplay{' + _formula(value) + '}\n'


def _prose(value: str, glyphs: dict[str, str]) -> str:
    """Only explicitly delimited math is TeX; ordinary prose is escaped."""
    tokens = re.compile(r'(`[^`]+`|(?<!\\)\$\$(?:\\.|[^\\])*?\$\$|(?<![\\$])\$(?!\$)(?:\\.|[^\\$])*?\$(?!\$))', re.S)
    parts = []
    for i, piece in enumerate(tokens.split(value)):
        if i % 2 == 0:
            parts.append(_text(piece, glyphs))
        elif piece.startswith('`'):
            parts.append(r'\texttt{' + _text(piece[1:-1]) + '}')
        else:
            parts.append(piece)
    return ''.join(parts)


def _row(label: str, content: str, glyphs: dict[str, str]) -> str:
    return r'\PrintRow{' + _text(label, glyphs) + '}{' + content + '}\n'


def _logical(node: dict[str, Any], glyphs: dict[str, str], trace: list[dict[str, Any]] | None = None,
             path: str = '') -> str:
    kind = node.get('kind')
    if kind == 'formula':
        rendered = _display(node['expr'], trace, path + '/expr', glyphs)
        return rendered if node['expr'].get('equation') else _row('', rendered, glyphs)
    if kind == 'let':
        _record(trace, {'kind': 'let', 'path': path, 'label': node['label'],
                        'binderIds': [b['id'] for b in node['bindings']]})
        shown = [_inline(b['formula'], trace, f'{path}/binding/{i}', glyphs) for i, b in enumerate(node['bindings'])]
        return _row(node['label'], r';\quad '.join(shown), glyphs) + _logical(node['body'], glyphs, trace, path + '/body')
    if kind == 'assumption':
        _record(trace, {'kind': 'assumption', 'path': path, 'label': node['label'],
                        'continuation': node['continuation'],
                        'binderIds': [b['id'] for b in node['bindings']]})
        premises = ''.join(_logical(premise, glyphs, trace, f'{path}/premise/{i}')
                           for i, premise in enumerate(node['premises']))
        continuation = _row(node['continuation'], '', glyphs) if node['continuation'] else ''
        body = _logical(node['body'], glyphs, trace, path + '/body')
        return (_row(node['label'], '', glyphs) + premises + continuation +
                '\\nobreak\n' + r'\begin{PrintScope}' + '\n' + body + r'\end{PrintScope}' + '\n')
    if kind == 'scope':
        _record(trace, {'kind': 'scope', 'path': path, 'label': node['label'],
                        'continuation': node['continuation'], 'binderIds': [b['id'] for b in node['bindings']]})
        shown = [_inline(b['formula'], trace, f'{path}/binding/{i}', glyphs) for i, b in enumerate(node['bindings'])]
        head = _row(node['label'], r';\quad '.join(shown)
                    + (r'\enspace ' + _text(node['continuation'], glyphs) if node['continuation'] else ''), glyphs)
        body = _logical(node['body'], glyphs, trace, path + '/body')
        # TeX alone decides whether the whole direct conclusion fits the line.
        # No branch or binder is regrouped by this compact physical layout.
        if node.get('compactBody') and node['body']['kind'] == 'formula' and shown:
            compact = (_text(node['label'], glyphs) + r'\enspace ' + r';\quad '.join(shown)
                       + (r'\enspace ' + _text(node['continuation'], glyphs) if node['continuation'] else '')
                       + r':\quad ' + _inline(node['body']['expr'], glyphs=glyphs))
            fallback = head + r'\begin{PrintScope}' + '\n' + body + r'\end{PrintScope}' + '\n'
            return r'\PrintCompact{' + compact + '}{' + fallback + '}\n'
        if node.get('joinNextScope') and node['body']['kind'] == 'scope':
            # Adjacent scope headers are kept in order; omit a redundant frame.
            return head + '\\nobreak\n' + body
        return head + '\\nobreak\n' + r'\begin{PrintScope}' + '\n' + body + r'\end{PrintScope}' + '\n'
    if kind == 'group':
        role = node['role']
        children = node['children']
        _record(trace, {'kind': 'group', 'path': path, 'role': role, 'label': node['label']})
        if role not in ('sequence', 'alternatives', 'equivalence') or not children:
            raise RenderError(f'Unsupported group: {role}')
        head = _row(node['label'], '', glyphs) if node['label'] else ''
        env = 'PrintConditions' if role == 'sequence' else 'enumerate'
        return (head + r'\begin{' + env + '}\n'
                + ''.join(r'\item ' + _logical(child, glyphs, trace, f'{path}/child/{i}')
                          for i, child in enumerate(children))
                + r'\end{' + env + '}\n')
    raise RenderError(f'Unsupported logical node: {kind}')


def _context(rows: list[dict[str, Any]], glyphs: dict[str, str],
             trace: list[dict[str, Any]] | None, path: str) -> str:
    return ''.join(_row(row['label'], r';\quad '.join(
        _inline(b['formula'], trace, f'{path}/{i}/binding/{j}', glyphs)
        for j, b in enumerate(row['bindings'])), glyphs)
        for i, row in enumerate(rows))


def _field(field: dict[str, Any], glyphs: dict[str, str],
           trace: list[dict[str, Any]] | None, path: str, version: int = 2) -> str:
    _record(trace, {'kind': 'field', 'path': path, 'id': field['id']})
    presentation = _field_presentation(field, version)
    heading = (r'\PrintFieldCaption{' + _text(presentation['caption'], glyphs) + '}\n') if presentation['caption'] else ''
    doc = (r'\PrintComment{' + _prose(presentation['description'], glyphs) + '}\n') if presentation['description'] else ''
    return r'\KeepIfFits{' + heading + doc + _logical(field['body'], glyphs, trace, path + '/body') + '}\n'


def _declaration(d: dict[str, Any], index: int, glyphs: dict[str, str],
                 trace: list[dict[str, Any]] | None, path: str, version: int = 2) -> str:
    introduction = _introduction(d, version)
    occurrence_key = d.get('occurrenceKey', d['id'])
    _record(trace, {'kind': 'declaration', 'path': path, 'id': d['id'], 'occurrenceKey': occurrence_key})
    tag = hashlib.sha256(occurrence_key.encode()).hexdigest()[:20]
    out = r'\PrintHeading{' + f'{index:02}' + '}{' + _text(d['title'], glyphs) + '}\n'
    out += r'\label{decl:' + tag + '}\n'
    if d.get('doc'):
        out += r'\PrintComment{' + _prose(d['doc'], glyphs) + '}\n'
    out += r'\PrintIdentity{Lean}{' + _text(d['name'].rsplit('.', 1)[-1], glyphs) + '}\n'
    if introduction['signature'] is not None:
        out += r'\PrintIdentity{Notation}{' + _inline(introduction['signature'], trace, path + '/introduction/signature', glyphs) + '}\n'
    out += '\\smallskip\n'
    kind = d['kind']
    if kind != 'literal':
        out += _context(d['contextRows'], glyphs, trace, path + '/context')
    if introduction['lead'] is not None:
        out += _display(introduction['lead'], trace, path + '/introduction/lead', glyphs)
    if introduction['label']:
        out += _row(introduction['label'], '', glyphs)
    if kind == 'literal':
        if d.get('writtenAs'):
            out += _display(d['writtenAs'], trace, path + '/writtenAs', glyphs)
        if d.get('source'):
            out += r'\begin{quote}\ttfamily ' + _text(d['source']['text'], glyphs) + r'\end{quote}' + '\n'
    elif kind == 'theorem':
        out += r'\begin{PrintStatement}' + '\n' + _logical(d['displayBody'], glyphs, trace, path + '/displayBody') + r'\end{PrintStatement}' + '\n'
    elif kind == 'definition':
        out += _logical(d['displayBody'], glyphs, trace, path + '/displayBody')
    elif kind == 'structure':
        for i, parent in enumerate(d['parents']):
            out += r'\begin{PrintInheritance}' + '\n'
            content = _inline(parent['type'], trace, f'{path}/parent/{i}/type', glyphs)
            if parent.get('receiver'):
                content += ' as ' + _inline(parent['receiver'], trace, f'{path}/parent/{i}/receiver', glyphs)
            out += _row('Extends', content, glyphs)
            if parent.get('components'):
                out += _row('with fields', _inline(parent['components'], trace, f'{path}/parent/{i}/components', glyphs), glyphs)
            out += r'\PrintInheritedLabel{Inherited fields}' + '\n'
            out += ''.join(_field(f, glyphs, trace, f'{path}/parent/{i}/field/{j}', version)
                           for j, f in enumerate(parent['fields']))
            out += r'\end{PrintInheritance}' + '\n'
        if d['fields']:
            out += r'\PrintInheritedLabel{' + _text(d['fieldsLabel'], glyphs) + '}\n'
            out += ''.join(_field(f, glyphs, trace, f'{path}/field/{i}', version)
                           for i, f in enumerate(d['fields']))
    else:
        raise RenderError(f'Unsupported declaration kind: {kind}')
    return r'\KeepIfFits{' + out + r'\label{decl-end:' + tag + '}' + '}\n'


_PREAMBLE = r'''\pdfinfoomitdate=1
\pdftrailerid{}
\documentclass[11pt,a4paper,fleqn]{article}
\usepackage[OT1]{fontenc}
\usepackage[left=36mm,right=19mm,top=21mm,bottom=21mm,headheight=14pt]{geometry}
\usepackage[expansion=false]{microtype}
\usepackage{xcolor,amsmath,amssymb,fancyhdr,enumitem,hyperref,needspace,mdframed}
% Presentation packages and mathematical macros are inserted here.
PRESENTATION_PACKAGES
\definecolor{ink}{HTML}{34343A}
\definecolor{muted}{HTML}{696970}
\definecolor{rule}{HTML}{D6D6DC}
\newsavebox{\PrintMeasureBox}
\newcommand{\PrintUnboxed}[1]{\par #1\par}
\newcommand{\KeepBlock}[2]{\par\begingroup\setbox\PrintMeasureBox=\vbox{\hsize=\linewidth\let\KeepIfFits\PrintUnboxed #2\par}\ifdim\dimexpr\ht\PrintMeasureBox+\dp\PrintMeasureBox\relax<#1\textheight\Needspace{\dimexpr\ht\PrintMeasureBox+\dp\PrintMeasureBox+6pt\relax}\fi #2\par\endgroup}
\newcommand{\KeepIfFits}[1]{\KeepBlock{0.70}{#1}}
\newcommand{\PrintHeading}[2]{\par\Needspace{6\baselineskip}\addvspace{11pt}\noindent\llap{\scriptsize\sffamily\color{muted}#1\hspace{5mm}}{\fontsize{12}{15}\selectfont\bfseries #2\par}\nobreak\vspace{3pt}}
\newcommand{\PrintSection}[2]{\par\Needspace{8\baselineskip}\addvspace{20pt}\noindent\llap{\small\sffamily\color{muted}#1\hspace{5mm}}{\fontsize{15}{18}\selectfont\sffamily\bfseries #2\par}\nobreak\vspace{5pt}{\color{rule}\hrule}\nobreak\vspace{5pt}}
\newcommand{\PrintIdentity}[2]{\par\nobreak\noindent\llap{\scriptsize\sffamily\color{muted}#1\hspace{5mm}}{\small #2}\par\nobreak}
\newcommand{\PrintComment}[1]{{\small\color{muted}#1\par}\nobreak\vspace{4pt}}
\newcommand{\PrintRow}[2]{\par\addvspace{3pt}\nointerlineskip\noindent\llap{\parbox[t]{25mm}{\raggedleft\sffamily\footnotesize\color{muted}\strut #1}\hspace{5mm}}\begin{minipage}[t]{\linewidth}\vspace{0pt}\raggedright #2\par\end{minipage}\par}
\providecommand{\PrintDisplay}[1]{\[\displaystyle #1\]}
\newcommand{\PrintFieldCaption}[1]{\par\addvspace{7pt}\noindent{\small\bfseries #1\par}\nobreak}
\newcommand{\PrintInheritedLabel}[1]{\par\addvspace{5pt}\noindent{\footnotesize\sffamily\color{muted}#1}\par\nobreak}
\newsavebox{\PrintCompactBox}
\newcommand{\PrintCompact}[2]{\sbox{\PrintCompactBox}{#1}\ifdim\wd\PrintCompactBox<\linewidth\ifdim\dimexpr\ht\PrintCompactBox+\dp\PrintCompactBox\relax>2\baselineskip #2\else\PrintRow{}{\usebox{\PrintCompactBox}}\fi\else #2\fi}
\newmdenv[leftline=true,rightline=false,topline=false,bottomline=false,linecolor=rule,linewidth=.7pt,innerleftmargin=6pt,innerrightmargin=0pt,innertopmargin=0pt,innerbottommargin=0pt,skipabove=0pt,skipbelow=0pt]{PrintScope}
\newmdenv[backgroundcolor=rule!18,linecolor=rule,linewidth=.4pt,roundcorner=3pt,innerleftmargin=8pt,innerrightmargin=8pt,innertopmargin=6pt,innerbottommargin=7pt,skipabove=7pt,skipbelow=6pt]{PrintInheritance}
\newmdenv[leftline=true,rightline=false,topline=false,bottomline=false,linecolor=rule,linewidth=1.3pt,innerleftmargin=9pt,innerrightmargin=0pt,innertopmargin=3pt,innerbottommargin=3pt,skipabove=5pt,skipbelow=3pt]{PrintStatement}
\newenvironment{PrintConditions}{\begin{list}{\textcolor{muted}{\scriptsize$\bullet$}}{\setlength{\leftmargin}{9pt}\setlength{\labelwidth}{4pt}\setlength{\labelsep}{5pt}\setlength{\topsep}{0pt}\setlength{\itemsep}{0pt}}}{\end{list}}
\hypersetup{colorlinks=true,linkcolor=ink,urlcolor=ink}
\pagestyle{fancy}\fancyhf{}\fancyfoot[L]{\footnotesize\color{muted}LeanPrint}\fancyfoot[R]{\footnotesize\thepage}
\renewcommand{\headrulewidth}{0.3pt}
\raggedbottom\raggedright\setlength{\emergencystretch}{3em}
\setlength{\parindent}{0pt}\setlength{\parskip}{0pt}
'''


def render_tex_with_trace(plan: dict[str, Any]) -> tuple[str, list[dict[str, Any]]]:
    """Return TeX and its independently observed semantic traversal trace."""
    declarations = declarations_of(plan)
    assets = plan['assets']
    glyphs = assets.get('glyphs') or {}
    if not isinstance(glyphs, dict):
        raise RenderError('Invalid glyph asset map')
    out = _PREAMBLE.replace('PRESENTATION_PACKAGES', assets.get('texPreamble', ''))
    out += r'\begin{document}' + '\n'
    out += r'{\fontsize{20}{24}\selectfont\bfseries\color{ink}' + _text(plan['title'], glyphs) + r'\par}' + '\n'
    trace: list[dict[str, Any]] = []
    count = 0
    section_index = 0

    def block(value: dict[str, Any], path: str) -> str:
        nonlocal count, section_index
        kind = value['kind']
        if kind == 'declaration':
            d = value['value']
            count += 1
            page_break = r'\clearpage' + '\n' if d.get('newPage') and count > 1 else ''
            return page_break + _declaration(d, count, glyphs, trace, path + '/declaration', plan['contractVersion'])
        if kind == 'attachedDeclarations':
            values = [value['owner'], *(item['declaration'] for item in value['attachments'])]
            out = ''
            for i, declaration in enumerate(values):
                count += 1
                out += _declaration(declaration, count, glyphs, trace, f'{path}/attached/{i}', plan['contractVersion'])
            return out
        if kind == 'section':
            section_index += 1
            title = r'\PrintSection{' + str(section_index) + '}{' + _text(value['title'], glyphs) + '}\n'
            return title + ''.join(block(c, f'{path}/child/{i}') for i, c in enumerate(value['children']))
        if kind == 'inclusion':
            return ''.join(block(c, f'{path}/child/{i}') for i, c in enumerate(value['children']))
        if kind == 'editorialGroup':
            heading = r'\PrintComment{' + _text(value['title'], glyphs) + '}\n'
            note = r'\PrintComment{' + _prose(value['note'], glyphs) + '}\n' if value['note'] else ''
            return heading + note + ''.join(block(c, f'{path}/child/{i}') for i, c in enumerate(value['children']))
        if kind == 'paragraph':
            return r'\PrintComment{' + _prose(value['text'], glyphs) + '}\n'
        if kind == 'formula':
            return _display(value['expr'], trace, path + '/expr', glyphs)
        if kind == 'literal':
            return r'\begin{quote}\ttfamily ' + _text(value['source']['text'], glyphs) + r'\end{quote}' + '\n'
        raise RenderError(f'Unsupported document block: {kind}')

    out += ''.join(block(b, f'block/{i}') for i, b in enumerate(plan['blocks']))
    if count != len(declarations):
        raise RenderError('Declaration traversal does not match ordered blocks')
    return out + r'\end{document}' + '\n', trace


def render_tex(plan: dict[str, Any]) -> str:
    """Return a complete `.tex` document from a canonical planned document."""
    return render_tex_with_trace(plan)[0]


if __name__ == '__main__':
    import argparse
    import json
    from pathlib import Path

    parser = argparse.ArgumentParser(description='Render a LeanPrint schema-3 plan to TeX')
    parser.add_argument('input', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('trace', nargs='?', type=Path)
    args = parser.parse_args()
    result, events = render_tex_with_trace(json.loads(args.input.read_text()))
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(result)
    trace_path = args.trace or args.output.with_name(args.output.name + '.trace.json')
    trace_path.parent.mkdir(parents=True, exist_ok=True)
    trace_path.write_text(json.dumps(events, ensure_ascii=False, indent=2) + '\n')
