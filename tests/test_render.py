"""Independent schema-3 renderer expectations and a real TeX/KaTeX smoke test."""
from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'python'))
from leanprint.render_tex import RenderError, _prose, declarations_of, render_tex_with_trace  # noqa: E402


def formula(tex: str, fallback: str | None = None) -> dict:
    return {'tex': tex, 'leanFallback': fallback}


def leaf(tex: str) -> dict:
    return {'kind': 'formula', 'expr': formula(tex)}


def binder(identity: str, tex: str) -> dict:
    return {'id': identity, 'formula': formula(tex)}


def declaration(identity: str, kind: str, body: dict, **extra) -> dict:
    return {'id': identity, 'name': identity, 'title': identity.rsplit('.', 1)[-1],
            'kind': kind, 'doc': '', 'leanType': '', 'hasSorry': False,
            'signature': None, 'contextRows': [], 'displayBody': body,
            'fields': [], 'parents': [], 'fieldsLabel': '', 'definitionLabel': '',
            'source': None, 'writtenAs': None, 'newPage': False,
            'htmlMacros': {}, **extra}


def specimen() -> dict:
    theorem = declaration('Sample.theorem', 'theorem', {
        'kind': 'scope', 'label': 'For every', 'assumptions': False,
        'bindings': [binder('bound-1', 'x : X')], 'continuation': 'satisfying',
        'compactBody': False, 'joinNextScope': False,
        'body': {'kind': 'group', 'role': 'sequence', 'label': 'Conditions',
                 'children': [leaf(r'P(x)'), leaf(r'Q(x)')]}},
        contextRows=[{'label': 'Parameters', 'bindings': [binder('theorem-param', 'z : Z')]}])
    definition = declaration('Sample.definition', 'definition', {
        'kind': 'let', 'label': 'Let', 'bindings': [binder('local-1', r'y := x + 1')],
        'body': {'kind': 'formula', 'expr': {
            'tex': r'f(x) := ', 'leanFallback': None,
            'equation': {'lhs': {'tex': r'f(x)', 'leanFallback': None},
                         'rhs': {'tex': '', 'leanFallback': 'opaqueLean & Ω'}}}}},
        contextRows=[{'label': 'Parameters', 'bindings': [binder('param-1', 'x : X')]}])
    inherited = {'id': 'Sample.Parent.value', 'name': 'value', 'doc': '',
                 'isProp': False, 'body': leaf(r'v : X'), 'inlineCandidate': True}
    own = {'id': 'Sample.structure.condition', 'name': 'condition', 'doc': '',
           'isProp': True, 'body': leaf(r'P(v)'), 'inlineCandidate': True}
    structure = declaration('Sample.structure', 'structure', leaf('X'),
        signature=formula(r'\foo'), fieldsLabel='Additional conditions',
        parents=[{'name': 'Sample.Parent', 'type': formula('Y'),
                  'components': None, 'fields': [inherited]}], fields=[own],
        htmlMacros={'\\foo': 'z'})
    literal = declaration('Sample.literal', 'literal', leaf('x'),
        writtenAs=formula('', '<img src=x onerror=alert(1)> & Ω'),
        source={'text': 'notation "<img>" => x', 'file': 'Sample.lean',
                'startByte': 1, 'endByte': 22})
    values = [theorem, definition, structure, literal]
    return {'schema': 3, 'contractVersion': 1, 'title': 'Specimen & scope',
            'assets': {'texPreamble': r'\newcommand{\foo}{z}' + '\n'
                       + r'\newcommand{\PrintDisplay}[1]{\[\displaystyle #1\]}',
                       'htmlMacros': {'\\foo': 'x'},
                       'glyphs': {'Ω': r'\ensuremath{\Omega}'}},
            'blocks': [{'kind': 'section', 'id': 'sample', 'title': 'Sample section',
                        'level': 1, 'children': [
                            {'kind': 'declaration', 'value': value} for value in values]}],
            'declarations': values}


def test_renderers():
    # Populate the synthetic renderer shorthand at the test boundary. Production
    # ingress remains strict and never infers omitted contract fields.
    plan = json.loads(subprocess.run(
        ['node', '--input-type=module', '-e',
         "import {completeFixturePlan} from './web/test_fixtures.ts'; "
         "let text=''; for await (const part of process.stdin) text += part; "
         "console.log(JSON.stringify(completeFixturePlan(JSON.parse(text))));"],
        cwd=ROOT, input=json.dumps(specimen()), text=True, capture_output=True, check=True).stdout)
    tex, tex_trace = render_tex_with_trace(plan)
    assert r'\PrintSection{1}{Sample section}' in tex
    assert r'\PrintInheritedLabel{Additional conditions}' in tex
    assert 'satisfying' in tex and 'bound-1' in json.dumps(tex_trace)
    assert r'z : Z' in tex
    assert any(e['path'].endswith('/declaration/context/0/binding/0') and e['tex'] == 'z : Z'
               for e in tex_trace)
    assert len([e for e in tex_trace if e['kind'] == 'declaration']) == 4
    assert len([e for e in tex_trace if e['kind'] == 'field']) == 2
    assert r'\texttt{<img src=x onerror=alert(1)> \& \ensuremath{\Omega}}' in tex
    assert r'\texttt{opaqueLean \& \ensuremath{\Omega}}' in tex

    with tempfile.TemporaryDirectory(prefix='leanprint-render-test-') as directory:
        out = Path(directory)
        (out / 'plan.json').write_text(json.dumps(plan, ensure_ascii=False))
        (out / 'document.tex').write_text(tex)
        env = os.environ.copy()
        env['KATEX_MODULE'] = '/home/jaume/Projects/Research/ChatGPT/LiveVerso/node_modules/katex/dist/katex.js'
        env['KATEX_CSS'] = '/home/jaume/Projects/Research/ChatGPT/LiveVerso/node_modules/katex/dist/katex.min.css'
        subprocess.run(['node', str(ROOT / 'web/render-cli.ts'), str(out / 'plan.json'),
                        str(out / 'document.html')], check=True, env=env, capture_output=True)
        html = (out / 'document.html').read_text()
        html_trace = json.loads((out / 'document.html.trace.json').read_text())
        assert html_trace == tex_trace
        assert '&lt;img src=x onerror=alert(1)&gt; &amp; Ω' in html
        assert 'data:font/woff2;base64,' in html
        assert 'class="logic-branch"' in html
        assert html.index('z : Z') < html.index('class="logic-scope')
        run = subprocess.run(['pdflatex', '-interaction=nonstopmode', '-halt-on-error',
                              '-output-directory', str(out), str(out / 'document.tex')],
                             text=True, capture_output=True)
        assert run.returncode == 0, run.stdout[-2500:]
        assert (out / 'document.pdf').stat().st_size > 1000


def test_bad_formula():
    plan = specimen()
    plan['blocks'][0]['children'][0]['value']['displayBody']['body']['children'][0]['expr'] = formula('')
    try:
        render_tex_with_trace(plan)
    except RenderError:
        pass
    else:
        raise AssertionError('unresolved formula was accepted')

    plan['contractVersion'] = 4
    try:
        render_tex_with_trace(plan)
    except RenderError as error:
        assert 'contract version' in str(error)
    else:
        raise AssertionError('unsupported plan contract version was accepted')
    del plan['contractVersion']
    try:
        render_tex_with_trace(plan)
    except RenderError as error:
        assert 'contract version' in str(error)
    else:
        raise AssertionError('missing plan contract version was accepted')
    plan['contractVersion'] = 1
    plan['blocks'][0]['children'][0]['value']['displayBody']['body']['children'][0]['expr'] = formula(r'\LeanCode{opaque}')
    plan['assets']['texPreamble'] = r'\newcommand{\LeanCode}[1]{\mathrm{#1}}'
    tex, _ = render_tex_with_trace(plan)
    assert r'\LeanCode{opaque}' in tex


def test_occurrence_keys_and_placeholder_fallback():
    one = declaration('Sample.same', 'theorem', leaf('x'), occurrenceKey='document/0/Sample.same')
    two = declaration('Sample.same', 'theorem', {'kind': 'formula',
        'expr': formula(r'\PrintUnsupported{Opaque}', 'opaqueGeneratedLean')},
        occurrenceKey='document/1/Sample.same')
    plan = {'schema': 3, 'contractVersion': 1, 'title': 'Repeated',
            'assets': {'texPreamble': '', 'htmlMacros': {}, 'glyphs': {}},
            'blocks': [{'kind': 'declaration', 'value': one},
                       {'kind': 'declaration', 'value': two}],
            'declarations': [one, two]}
    tex, trace = render_tex_with_trace(plan)
    assert 'opaqueGeneratedLean' in tex
    import re
    labels = re.findall(r'\\label\{decl:([^}]+)\}', tex)
    assert len(labels) == len(set(labels)) == 2
    assert [e['occurrenceKey'] for e in trace if e['kind'] == 'declaration'] == [
        'document/0/Sample.same', 'document/1/Sample.same']


def test_contract_two_structural_index_and_legacy_consistency():
    plan = specimen()
    first = plan['blocks'][0]['children'][0]['value']
    assert declarations_of(plan)[0] is first
    v1_trace = render_tex_with_trace(plan)[1]
    plan['contractVersion'] = True
    try:
        declarations_of(plan)
    except RenderError as error:
        assert 'contract version' in str(error)
    else:
        raise AssertionError('boolean plan contract version was accepted')
    plan['contractVersion'] = 1
    plan['declarations'] = [{**plan['declarations'][0], 'hasSorry': 1},
                            *plan['declarations'][1:]]
    try:
        declarations_of(plan)
    except RenderError as error:
        assert 'contradicts ordered blocks' in str(error)
    else:
        raise AssertionError('different JSON primitive types were treated as identical')
    plan['declarations'] = [{**plan['declarations'][0], 'title': 'Contradictory'},
                            *plan['declarations'][1:]]
    try:
        declarations_of(plan)
    except RenderError as error:
        assert 'contradicts ordered blocks' in str(error)
    else:
        raise AssertionError('contradictory legacy index was accepted')
    del plan['declarations']
    plan['contractVersion'] = 2
    assert declarations_of(plan)[0] is first
    assert render_tex_with_trace(plan)[1] == v1_trace
    plan['declarations'] = [first]
    try:
        declarations_of(plan)
    except RenderError as error:
        assert 'must not serialize' in str(error)
    else:
        raise AssertionError('v2 duplicate index was accepted')


def test_escaped_prose_delimiters():
    value = r'Plain $x^2$ and `name` plus escaped \$$x$$.'
    tex = _prose(value, {})
    assert '$x^2$' in tex
    assert r'\texttt{name}' in tex
    assert r'\textbackslash{}\$\$x\$\$' in tex


def test_editorial_choices_and_legacy_projection():
    plan = specimen()
    values = plan.pop('declarations')
    plan['contractVersion'] = 3
    for value in values:
        value['introduction'] = {'signature': value['signature'], 'lead': None, 'label': ''}
        for field in value['fields'] + [f for p in value['parents'] for f in p['fields']]:
            field['doc'] = 'Retained source description'
            field['presentation'] = {'caption': 'Chosen caption', 'description': ''}
    definition = values[1]
    definition['signature'] = formula('originalSignature')
    definition['lhs'] = formula('selectedLHS')
    definition['definitionLabel'] = 'means:'
    definition['introduction'] = {'signature': definition['lhs'], 'lead': None, 'label': 'means:'}
    tex, trace = render_tex_with_trace(plan)
    leaves = [event['tex'] for event in trace if event['kind'] == 'formula']
    assert 'originalSignature' not in leaves and leaves.count('selectedLHS') == 1
    assert 'Chosen caption' in tex and 'Retained source description' not in tex
    assert definition['signature']['tex'] == 'originalSignature'
    assert any(event['path'].endswith('/introduction/signature') and event['tex'] == 'selectedLHS'
               for event in trace)
    import copy
    unnamed = copy.deepcopy(plan)
    for value in declarations_of(unnamed):
        for field in value['fields'] + [f for p in value['parents'] for f in p['fields']]:
            field['presentation']['caption'] = ''
    unnamed_tex, unnamed_trace = render_tex_with_trace(unnamed)
    assert r'\PrintFieldCaption{' not in unnamed_tex.split(r'\begin{document}', 1)[1]
    assert unnamed_trace == trace
    historical = copy.deepcopy(plan)
    historical['contractVersion'] = 2
    for value in historical['blocks'][0]['children']:
        declaration = value['value']
        declaration.pop('introduction')
        for field in declaration['fields'] + [f for p in declaration['parents'] for f in p['fields']]:
            field.pop('presentation')
    old_tex, old_trace = render_tex_with_trace(historical)
    assert 'Retained source description' in old_tex
    assert {event['tex'] for event in old_trace if event['kind'] == 'formula'} >= {
        'originalSignature', 'selectedLHS'}
    del definition['introduction']['lead']
    try:
        render_tex_with_trace(plan)
    except RenderError as error:
        assert 'introduction' in str(error)
    else:
        raise AssertionError('Incomplete v3 editorial record accepted')


def test_current_core_assumption_and_nested_fallback():
    plan = json.loads((ROOT / 'experiments/core/sample-plan.json').read_text())
    tex, tex_trace = render_tex_with_trace(plan)
    assumption = next(e for e in tex_trace if e['kind'] == 'assumption')
    assert assumption['label'] == 'If' and assumption['binderIds'] == ['proof/premise']
    premise_path = assumption['path'] + '/premise/0'
    assert next(e for e in tex_trace if e['path'] == premise_path)['label'] == 'For every'
    assert 'RAW quantified summary' not in tex
    assert r'\frac{\texttt{mystery x}}{2}' in tex

    with tempfile.TemporaryDirectory(prefix='leanprint-core-render-test-') as directory:
        out = Path(directory)
        env = os.environ.copy()
        env['KATEX_MODULE'] = '/home/jaume/Projects/Research/ChatGPT/LiveVerso/node_modules/katex/dist/katex.js'
        env['KATEX_CSS'] = '/home/jaume/Projects/Research/ChatGPT/LiveVerso/node_modules/katex/dist/katex.min.css'
        env['LEANPRINT_INTERACTIVE_REFERENCES'] = '1'
        subprocess.run(['node', str(ROOT / 'web/render-cli.ts'),
                        str(ROOT / 'experiments/core/sample-plan.json'), str(out / 'document.html')],
                       check=True, env=env, capture_output=True)
        html = (out / 'document.html').read_text()
        assert json.loads((out / 'document.html.trace.json').read_text()) == tex_trace
        assert 'RAW quantified summary' not in html
        assert 'mystery x' in html and 'katex-error' not in html


if __name__ == '__main__':
    test_renderers()
    test_bad_formula()
    test_occurrence_keys_and_placeholder_fallback()
    test_contract_two_structural_index_and_legacy_consistency()
    test_escaped_prose_delimiters()
    test_editorial_choices_and_legacy_projection()
    test_current_core_assumption_and_nested_fallback()
    print('renderer tests passed')
