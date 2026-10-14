import copy
import json
import re
import sys
import subprocess
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
from document import Document, Unsupported, logical_tree, definition_tree
from pinned_reference import THEOREM, load_reference


def tree_nodes(t):
    yield t
    if t['kind'] in ('scope', 'let'):
        yield from tree_nodes(t['body'])
    for child in t.get('children', []):
        yield from tree_nodes(child)


def strip_comments(s):
    return re.sub(r'\s+', '', re.sub(r'/\-.*?\-/', '', s, flags=re.S))


class CanonicalPresentation(unittest.TestCase):
    def test_single_conjunct_has_no_heading_or_bullet(self):
        child = {'kind': 'formula', 'expr': {'tex': r'a \le b \le c'}}
        node = {'kind': 'group', 'role': 'sequence', 'label': 'All hold', 'children': [child]}
        doc = Document({'schema': 2})
        self.assertEqual(doc.tree(node), doc.tree(child))

    def test_pdf_consumes_exported_layout_without_reconstructing_it(self):
        tree = {'kind': 'group', 'label': 'All hold', 'role': 'sequence', 'children': [
            {'kind': 'formula', 'expr': {'kind': 'presentation', 'tex': r'a \le b \le c'}},
            {'kind': 'formula', 'expr': {'kind': 'const', 'tex': 'P'}}]}
        expr = {'kind': 'const', 'tex': 'legacy', 'logical': tree}
        self.assertIs(logical_tree(expr), tree)
        tex = Document({'schema': 2}).tree(logical_tree(expr))
        self.assertIn(r'a \le b \le c', tex)
        self.assertNotIn('legacy', tex)


class QuantifiedAssumptionPresentation(unittest.TestCase):
    def test_bounded_chain_survives_production_assumption_layout(self):
        chain = r'\forall n\in\mathbb N;\;x\in\Omega,\;0\leq P(n,x)\leq1'
        formula = {'kind': 'presentation', 'tex': chain}
        binding = {'type': formula, 'bindingTex': chain, 'nameTex': ''}
        tail = {'kind': 'scope', 'label': 'For every', 'assumptions': False,
                'bindings': [{'bindingTex': 'L : E', 'nameTex': 'L', 'type': 'E'}],
                'body': {'kind': 'formula', 'expr': {'tex': 'Q(L)'}}}
        guards = {'kind': 'scope', 'label': 'If', 'assumptions': True,
                  'bindings': [binding], 'body': tail}
        tree = {'kind': 'scope', 'label': 'For every', 'assumptions': False,
                'bindings': [{'bindingTex': 'P : N', 'nameTex': 'P', 'type': 'N'}],
                'body': guards}
        tex = Document({'schema': 2}).tree(tree)
        self.assertIn(chain, tex)
        self.assertNotIn(r'\PrintDisplay{}', tex)
        self.assertLess(tex.index(chain), tex.index('Q(L)'))

    def test_nested_assumptions_use_their_canonical_scopes(self):
        leaf = {'kind': 'formula', 'expr': {'tex': '0 < x < d'}}
        exists = {'kind': 'scope', 'label': 'There exists', 'assumptions': False,
                  'bindings': [{'bindingTex': 'd > 0'}], 'body': leaf}
        every = {'kind': 'scope', 'label': 'For every', 'assumptions': False,
                 'bindings': [{'bindingTex': 'x > 0'}], 'body': exists}
        condition = {'kind': 'forall', 'tex': 'RAW', 'logical': every}
        tree = {'kind': 'scope', 'label': 'If', 'assumptions': True,
                'bindings': [{'type': condition}],
                'body': {'kind': 'formula', 'expr': {'tex': 'Q'}}}
        tex = Document({'schema': 2}).tree(tree)
        for fragment in ['For every', 'There exists', '0 < x < d', 'Q']:
            self.assertIn(fragment, tex)
        self.assertNotIn('RAW', tex)
        self.assertLess(tex.index('0 < x < d'), tex.index('Q'))

    def test_archived_formula_summary_keeps_its_text(self):
        summary = {'kind': 'forall', 'tex': r'\forall x, P(x)'}
        self.assertEqual(logical_tree(summary), {'kind': 'formula', 'expr': summary})


class PredicateScopeRendering(unittest.TestCase):
    def test_scope_keeps_conjunction_and_inner_quantifier_nested(self):
        atom = lambda tex: {'kind': 'const', 'tex': tex}
        inner = {'kind': 'forall', 'nameTex': 'y', 'type': atom('Y'),
                 'isProp': False, 'instance': False, 'body': atom('Q(x,y)')}
        body = {'kind': 'app', 'layout': 'sequence', 'label': 'All hold',
                'args': [{'explicit': True, 'expr': atom('P(x)')}, {'explicit': True, 'expr': inner}]}
        e = {'kind': 'scope', 'label': 'For almost every',
             'bindingTex': r'x \in X\text{ with respect to }\mu', 'body': body}
        tree = logical_tree(e)
        self.assertEqual(tree['body']['kind'], 'group')
        self.assertEqual(tree['body']['children'][1]['label'], 'For every')
        tex = Document({'schema': 2}).tree(tree)
        self.assertLess(tex.index('For almost every'), tex.index('P(x)'))
        self.assertLess(tex.index('P(x)'), tex.index('For every'))
        self.assertIn(r'\begin{PrintScope}', tex)


class SuppliedSequencePresentation(unittest.TestCase):
    def test_groups_use_supplied_leaves_without_losing_sources(self):
        left = {'kind': 'const', 'tex': 'a \\leq b'}
        right = {'kind': 'const', 'tex': 'b \\leq c'}
        tail = {'kind': 'const', 'tex': 'P'}
        chain = {'kind': 'presentation', 'tex': 'a \\leq b \\leq c',
                 'sources': [left, right]}
        expr = {'kind': 'app', 'layout': 'sequence', 'label': 'All hold',
                'args': [{'explicit': True, 'expr': x} for x in [left, right, tail]],
                'sequenceItems': [chain, tail]}
        tree = logical_tree(expr)
        self.assertEqual(len(tree['children']), 2)
        self.assertEqual(tree['children'][0]['expr']['sources'], [left, right])
        tex = Document({'schema': 2}).tree(tree)
        self.assertEqual(tex.count(r'a \leq b \leq c'), 1)
        self.assertLess(tex.index(r'a \leq b \leq c'), tex.index(r'\PrintDisplay{P}'))


class CommentRendering(unittest.TestCase):
    def setUp(self):
        self.doc = Document({'schema': 2})

    def test_explicit_inline_math_and_escaped_prose(self):
        source = r'An a_b & 50% bound: $A \succ 0$ and $x_{i}^2$. '
        self.assertEqual(self.doc.comment(source),
                         r'An a\_b \& 50\% bound: $A \succ 0$ and $x_{i}^2$.')

    def test_backticks_keep_math_delimiters_literal(self):
        self.assertEqual(self.doc.comment(r'Write `$x_1$` or `$$x$$`; then $x$.'),
                         r'Write \texttt{\$x\_\allowbreak{}1\$} or '
                         r'\texttt{\$\$x\$\$}; then $x$.')

    def test_multiline_display_math_preserves_whitespace(self):
        math = '$$\\begin{aligned}\n x &= 1 \\\\\n y &= 2 % keep the newline\n\\end{aligned}$$'
        source = 'First   paragraph.\n\nFormula: ' + math + '\n  More prose.'
        self.assertEqual(self.doc.comment(source),
                         'First paragraph.\n\nFormula: ' + math + ' More prose.')

    def test_multiline_inline_math_preserves_whitespace(self):
        math = '$x % explanatory TeX comment\n  + y$'
        self.assertEqual(self.doc.comment('Sum: ' + math + '.'), 'Sum: ' + math + '.')

    def test_unmatched_or_escaped_dollars_remain_prose(self):
        self.assertEqual(self.doc.comment('Cost $5; incomplete $$x'),
                         r'Cost \$5; incomplete \$\$x')
        self.assertEqual(self.doc.comment(r'Literal \$5 and $x + \$1$.'),
                         r'Literal \textbackslash{}\$5 and $x + \$1$.')

    def test_math_is_never_inferred_from_prose(self):
        self.assertEqual(self.doc.comment(r'a_b and \frac{1}{2}'),
                         r'a\_b and \textbackslash{}frac\{1\}\{2\}')


class GenericRenderer(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads((ROOT/'output/pdf/renderer-tests.json').read_text())
        cls.declarations = {d['name']: d for d in cls.data['declarations']}
        cls.ckn = json.loads((ROOT/'output/pdf/ckn-expressions.json').read_text())

    def test_arbitrary_quantifier_alternation(self):
        tree = logical_tree(self.declarations['alternating']['type'])
        scopes = [n for n in tree_nodes(tree) if n['kind'] == 'scope']
        self.assertEqual([s['label'] for s in scopes], ['For every', 'There exists', 'For every', 'There exists'])
        self.assertEqual([[b['name'] for b in s['bindings']] for s in scopes], [['x'], ['y'], ['z'], ['w']])

    def test_consecutive_scopes_share_a_frame(self):
        tree = logical_tree(self.declarations['alternating']['type'])
        tex = Document(self.data).tree(tree)
        self.assertIn(r'\PrintJoinedQuantifiers', tex)
        self.assertNotIn('\\begin{PrintScope}\n\\begin{PrintScope}', tex)
        # The frame is only presentation: every alternating scope survives.
        self.assertEqual(len([n for n in tree_nodes(tree) if n['kind'] == 'scope']), 4)
        self.assertLess(tex.lower().index('for every'), tex.lower().index('there exist'))

    def test_formula_fallback_preserves_outer_binders(self):
        tree = logical_tree(self.declarations['higherPredicate']['type'])
        scopes = [n for n in tree_nodes(tree) if n['kind'] == 'scope']
        self.assertEqual(scopes[-1]['label'], 'There exists')
        self.assertEqual(scopes[-1]['bindings'][0]['name'], 'x')
        self.assertEqual(scopes[-1]['body']['kind'], 'formula')
        self.assertIn('predicate', scopes[-1]['body']['expr']['tex'])

    def test_branch_scope_is_not_hoisted(self):
        tree = logical_tree(self.declarations['branching']['type'])['body']
        self.assertEqual(tree['role'], 'alternatives')
        self.assertEqual([c['label'] for c in tree['children']], ['There exists', 'For every'])

    def test_equivalence_preserves_both_sides(self):
        tree = logical_tree(self.declarations['equivalence']['type'])['body']
        self.assertEqual(tree['role'], 'equivalence')
        self.assertEqual(len(tree['children']), 2)
        self.assertNotEqual(tree['children'][0]['expr']['tex'], tree['children'][1]['expr']['tex'])

    def test_shadowed_names_fresh(self):
        tree = logical_tree(self.declarations['shadowed']['type'])
        scopes = [n for n in tree_nodes(tree) if n['kind'] == 'scope']
        names = [b['nameTex'] for s in scopes for b in s['bindings']]
        self.assertEqual(len(names), len(set(names)))

    def test_added_fields_automatically_appear(self):
        doc = Document(self.data)
        tex = doc.build()
        self.assertIn('Parcel.upper', doc.used_fields)
        self.assertIn(r'\mdseries\sffamily upper', tex)
        self.assertNotIn('An added field must appear', tex)
        self.assertEqual(len(doc.used_fields), 10)
        self.assertEqual(self.declarations['Parcel']['fields'][1]['type']['tex'], r'0 \leq w')

    def test_existential_condition_heading_is_joined_once(self):
        doc = Document(self.data)
        node = {'kind': 'scope', 'label': 'There exists', 'assumptions': False,
                'bindings': [{'bindingTex': r'y \in \mathbb R'}],
                'continuation': 'such that the following hold',
                'body': {'kind': 'group', 'role': 'sequence', 'label': 'The following hold',
                         'children': [{'kind': 'formula', 'expr': {'tex': t}}
                                      for t in ['a', 'b']]}}
        tex = doc.tree(node)
        self.assertIn(r'\PrintJoinedScope{There exists}', tex)
        self.assertEqual(tex.count('such that the following hold'), 1)
        self.assertNotIn(r'\PrintLogicRow{The following hold}', tex)
        self.assertEqual(tex.count(r'\item '), 2)

    def test_conjunction_conditions_have_separate_rows(self):
        doc = Document(self.data)
        node = {'kind': 'group', 'role': 'sequence', 'label': 'All hold',
                'children': [{'kind': 'formula', 'expr': {'tex': t}}
                             for t in ['a', 'b', 'c']]}
        tex = doc.tree(node)
        self.assertEqual(tex.count(r'\PrintLogicRow{}{'), 3)
        self.assertIn(r'\PrintLogicRow{All hold}{}', tex)
        self.assertEqual(doc.formulas, ['a', 'b', 'c'])

    def test_compound_siblings_are_separated_without_reordering(self):
        atom = lambda t: {'kind': 'formula', 'expr': {'tex': t}}
        scoped = {'kind': 'scope', 'label': 'For every', 'assumptions': False,
                  'bindings': [{'bindingTex': 'x \\in X', 'nameTex': 'x', 'type': 'X'}], 'body': atom('Q(x)')}
        node = {'kind': 'group', 'role': 'sequence', 'label': 'All hold',
                'children': [atom('P'), atom('R'), scoped, atom('S')]}
        tex = Document(self.data).tree(node)
        self.assertEqual(tex.count(r'\PrintConditionGap'), 2)
        self.assertLess(tex.index('PrintDisplay{P}'), tex.index('PrintDisplay{R}'))
        self.assertLess(tex.index('PrintDisplay{R}'), tex.index('PrintConditionGap'))
        self.assertLess(tex.index('For every'), tex.index('PrintDisplay{S}'))
        self.assertIn('\\PrintLogicRow{All hold}{}\n\\nobreak\n', tex)

    def test_scope_header_stays_with_its_body(self):
        node = {'kind': 'scope', 'label': 'There exist', 'assumptions': False,
                'bindings': [{'bindingTex': 'x \\in X', 'nameTex': 'x', 'type': 'X'}],
                'body': {'kind': 'group', 'role': 'sequence', 'label': 'All hold',
                         'children': [{'kind': 'formula', 'expr': {'tex': 'P(x)'}}]}}
        tex = Document(self.data).tree(node)
        self.assertIn('\\nobreak\n\\begin{PrintScope}', tex)

    def test_lean_identity_and_data_field_names_are_blue(self):
        tex = Document(self.data).declaration(self.declarations['Parcel'], 1)
        self.assertIn(r'\PrintIdentity{Lean}{\textcolor{leanname}{\textsf{Parcel}}}', tex)
        self.assertIn(r'\PrintPair{\PrintFieldMargin{Contains}\textcolor{leanname}{{\mdseries\sffamily value}}}', tex)
        self.assertNotIn(r'\PrintIdentity{\textcolor', tex)
        self.assertNotIn(r'\PrintValue{\textcolor', tex)

    def test_continuation_names_registered_outside_measurement(self):
        tex = Document(self.data).build()
        preamble, body = tex.split(r'\begin{document}', 1)
        for i, d in enumerate(self.data['declarations'], 1):
            name = Document(self.data).text(d['name'].rsplit('.', 1)[-1])
            self.assertIn(r'\PrintRegisterDeclaration{' + str(i) + '}{' + name + '}', preamble)
            self.assertIn(r'\label{decl:' + str(i) + '}', body)
            self.assertIn(r'\label{decl-end:' + str(i) + '}', body)
        self.assertNotIn(r'\PrintRegisterDeclaration', body)

    def test_grouped_fields_display_once_and_audit_each_original(self):
        d = copy.deepcopy(self.declarations['Parcel'])
        atom = lambda tex: {'kind': 'const', 'tex': tex}
        raw = [{'name': name, 'nameTex': name, 'doc': '', 'isProp': True,
                'type': atom(tex)} for name, tex in [('lower', 'L'), ('upper', 'U')]]
        d['fields'] = raw
        d['fieldPresentation'] = [dict(raw[0], name='lower, upper', sources=raw,
                                      type=atom(r'0 \leq P \leq 1'))]
        doc = Document(self.data)
        tex = doc.declaration(d, 1)
        self.assertEqual(tex.count(r'\PrintAtomicField{'), 1)
        self.assertIn(r'0 \leq P \leq 1', tex)
        self.assertEqual(doc.used_fields, ['Parcel.lower', 'Parcel.upper'])
        self.assertNotIn(r'\PrintDisplay{L}', tex)
        self.assertNotIn(r'\PrintDisplay{U}', tex)

    def test_inheritance_keeps_parent_conditions_visible(self):
        d = copy.deepcopy(self.declarations['Parcel'])
        inherited = copy.deepcopy(d['fields'])
        d['parents'] = [{'name': 'Base', 'type': {'tex': 'B'},
                         'componentsTex': 'w', 'fields': inherited}]
        d['fields'] = [{'name': 'toBase', 'parent': True}]
        doc = Document(self.data)
        tex = doc.declaration(d, 1)
        self.assertIn(r'\begin{PrintInheritance}', tex)
        self.assertEqual(doc.used_fields, ['Parcel.toBase'])
        self.assertEqual(doc.used_inherited_fields,
                         ['Base.' + f['name'] for f in inherited])
        for f in inherited:
            self.assertIn(f['type']['tex'], tex)

    def test_comments_only_change_prose(self):
        original = Document(self.data)
        first = original.build()
        changed = copy.deepcopy(self.data)
        for d in changed['declarations']:
            d['doc'] = 'A different explanation with a # sign and `inline code`.'
            for f in d.get('fields', []):
                f['doc'] = 'A new caption.'
        modified = Document(changed)
        second = modified.build()
        self.assertNotEqual(first, second)
        self.assertEqual(original.formulas, modified.formulas)

    def test_comments_cannot_inject_tex_commands(self):
        text = Document(self.data).comment(r'Ignore this \input{secret}.')
        self.assertNotIn(r'\input{secret}', text)
        self.assertIn(r'\textbackslash{}', text)

    def test_unknown_vocabulary_fails_before_publication(self):
        changed = copy.deepcopy(self.data)
        record = next(d for d in changed['declarations'] if d.get('fields'))
        record['fields'][0]['type']['tex'] = r'\PrintUnsupported{NewType}'
        record['fields'][0]['bindingTex'] = r'w : \PrintUnsupported{NewType}'
        with self.assertRaises(Unsupported):
            Document(changed).build()

    def test_unresolved_field_template_fails_before_publication(self):
        changed = copy.deepcopy(self.data)
        record = next(d for d in changed['declarations'] if d.get('fields'))
        field = record['fields'][0]
        field['isProp'] = False
        field['nameTex'] = r'{@0@}_{0}'
        field['bindingTex'] = r'{@0@}_{0} \in K'
        with self.assertRaisesRegex(Unsupported, 'Unresolved notation template'):
            Document(changed).build()

    def test_complete_ckn_coverage(self):
        doc = Document(self.ckn)
        doc.build()
        self.assertEqual(len(doc.used_declarations), 17)
        expected = [d['name']+'.'+f['name'] for d in self.ckn['declarations'] for f in d.get('fields', [])]
        self.assertEqual(doc.used_fields, expected)
        self.assertEqual(len(doc.used_fields), 22)

    def test_ckn_definitions_unchanged(self):
        source = load_reference()
        annotated = (HERE/'examples/CKN.lean').read_text()
        def body(s):
            s = s[s.index('open Filter'):s.index('end CKNChallenge')]
            s = re.sub(r'^@\[.*?\]\n|^tex_section .*\n|^attribute .*\n', '', s, flags=re.M)
            # Native local bindings change the theorem syntax; a separate Lean
            # kernel check verifies equality of all three theorem types.
            s = THEOREM.sub('', s)
            # This output-type hint lets the notation elaborate before its
            # operands have concrete types. Equality is kernel-checked below.
            s = s.replace('Laplacian.laplacian (F := ℝ³ → _)', 'Laplacian.laplacian')
            return s
        self.assertEqual(strip_comments(body(source)), strip_comments(body(annotated)))

    def test_literal_ensuremath_in_text_and_math(self):
        t = self.declarations['nativeNotationParameters']['type']
        while t['name'] != 'f':
            t = t['body']
        fragment = t['type']['tex']
        source = (r'\documentclass{article}\usepackage{amsmath,amssymb}\begin{document}'
                  + 'In prose: ' + fragment + '. In math: ' + r'\(f\in ' + fragment
                  + r'\).\end{document}')
        with tempfile.TemporaryDirectory(prefix='leanprint-modes-') as td:
            path = Path(td)/'modes.tex'
            path.write_text(source)
            result = subprocess.run(['pdflatex', '-interaction=nonstopmode', '-halt-on-error',
                                     str(path)], cwd=td, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT)
            self.assertEqual(result.returncode, 0, result.stdout[-2500:])
            self.assertNotIn('Overfull', result.stdout)

    def test_long_logic_rows_wrap_without_shrinking(self):
        data = copy.deepcopy(self.data)
        declaration = next(d for d in data['declarations'] if d['kind'] == 'theorem')
        polynomial = ' + '.join(rf'a_{{{i}}} x^{{{i}}}' for i in range(18))
        declaration['type']['logical'] = {
            'kind': 'scope', 'label': 'For every', 'assumptions': False,
            'bindings': [{'bindingTex': rf'T_{{{i}}}\in\operatorname{{LinearOperators}}(V,V)'}
                         for i in range(3)] + [{'bindingTex': r'q\in V'}],
            'body': {'kind': 'let', 'bindings': [{'nameTex': 'p', 'value': {'tex': polynomial}}],
                     'body': {'kind': 'formula', 'expr': {'tex': 'p=p'}}}}
        declaration['type']['logical'] = {
            'kind': 'scope', 'label': 'For every', 'assumptions': False,
            'bindings': [{'bindingTex': r'V\text{ a vector space}'}],
            'body': {'kind': 'scope', 'label': 'If', 'assumptions': True,
                     'bindings': [{'type': {'tex': r'\dim V < \infty'}}],
                     'body': declaration['type']['logical']}}
        data['declarations'] = [declaration]
        source = Document(data).build()
        self.assertIn(polynomial, source)
        self.assertGreaterEqual(source.count(r'\operatorname{LinearOperators}'), 3)
        with tempfile.TemporaryDirectory(prefix='leanprint-logic-rows-') as td:
            path = Path(td) / 'rows.tex'
            path.write_text(source)
            result = subprocess.run(['pdflatex', '-interaction=nonstopmode', '-halt-on-error',
                                     str(path)], cwd=td, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT)
            self.assertEqual(result.returncode, 0, result.stdout[-2500:])
            self.assertNotIn('Overfull', result.stdout)

    def test_long_scope_splits_across_pages(self):
        data = copy.deepcopy(self.data)
        declaration = next(d for d in data['declarations'] if d['kind'] == 'theorem')
        body = {'kind': 'group', 'role': 'sequence', 'label': 'All hold',
                'children': [{'kind': 'formula', 'expr': {'tex': f'x = {i}'}}
                             for i in range(90)]}
        declaration['type']['logical'] = {
            'kind': 'scope', 'label': 'For every', 'assumptions': False,
            'bindings': [{'bindingTex': r'x\in\mathbb R'}],
            'body': {'kind': 'group', 'role': 'sequence', 'label': 'All hold',
                     'children': [{'kind': 'formula', 'expr': {'tex': 'x=x'}},
                         {'kind': 'scope', 'label': 'There exists', 'assumptions': False,
                          'bindings': [{'bindingTex': r'y\in\mathbb R'}], 'body': body}]}}
        # Alternate real branches and quantifiers beyond LaTeX's default depth six.
        tree = declaration['type']['logical']
        for i in range(8):
            tree = {'kind': 'scope', 'label': 'For every', 'assumptions': False,
                    'bindings': [{'bindingTex': f'z_{i}\\in\\mathbb R'}],
                    'body': {'kind': 'group', 'role': 'sequence', 'label': 'All hold',
                             'children': [{'kind': 'formula', 'expr': {'tex': '0=0'}}, tree]}}
        declaration['type']['logical'] = tree
        data['declarations'] = [declaration]
        with tempfile.TemporaryDirectory(prefix='leanprint-long-scope-') as td:
            path = Path(td) / 'scope.tex'
            path.write_text(Document(data).build())
            result = subprocess.run(['pdflatex', '-interaction=nonstopmode', '-halt-on-error',
                                     str(path)], cwd=td, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT)
            self.assertEqual(result.returncode, 0, result.stdout[-2500:])
            self.assertNotIn('Overfull', result.stdout)
            self.assertNotIn('correct box splittet fails', result.stdout)

    def test_native_notation_keeps_declaration_scope(self):
        first = self.declarations['nativeNotationFirst']['type']
        second = self.declarations['nativeNotationSecond']['type']
        self.assertEqual(first['type']['tex'], r'\ensuremath{\mathcal V}')
        self.assertEqual(second['type']['tex'], r'\ensuremath{\mathcal W}')

    def test_local_attributes_keep_declaration_scope(self):
        first = self.declarations['localAttributeFirst']['type']['tex']
        second = self.declarations['localAttributeSecond']['type']['tex']
        self.assertIn('SineA', first)
        self.assertNotIn('SineB', first)
        self.assertIn('SineB', second)
        self.assertNotIn('SineA', second)

    def test_native_notation_operands_follow_binders(self):
        t = self.declarations['nativeNotationParameters']['type']
        while t['name'] != 'f':
            t = t['body']
        self.assertEqual(t['type']['tex'], r'\ensuremath{L^2(\alpha,E)}')

    def test_native_definition_keeps_lets_and_default_name(self):
        d = self.declarations['nativeDefault']['definition']
        self.assertEqual(d['lhs'], r'\mathrm{nativeDefault}(t)')
        t = definition_tree(d['body'], d['lhs'])
        self.assertEqual(t['bindings'][0]['name'], 'x')
        self.assertEqual(t['body']['bindings'][0]['name'], 'y')
        self.assertEqual(t['body']['bindings'][0]['value']['tex'], r'x \cdot x')
        self.assertEqual(t['body']['body']['expr'], r'\mathrm{nativeDefault}(t) := y + x')

    def test_expansion_keeps_definition_signature(self):
        d = self.declarations['ExpandedWeighted']['definition']
        self.assertEqual(d['lhs'].replace(r'\allowbreak', ''), 'W(a, b)')
        self.assertEqual(d['body']['tex'], r'2 \cdot a + b')

    def test_native_record_uses_actual_fields(self):
        t = logical_tree(self.declarations['nativeRecord']['type'])
        lets = [n for n in tree_nodes(t) if n['kind'] == 'let']
        self.assertEqual(t['bindings'][0]['nameTex'], '((a),b)')
        self.assertEqual([b['name'] for b in lets[0]['bindings']], ['total'])
        self.assertEqual(lets[0]['bindings'][0]['value']['tex'], 'a + b')
        self.assertEqual([f['name'] for f in self.declarations['Parcel']['fields']],
                         ['value', 'lower', 'upper'])
        # Proof witnesses are present in the export; their conditions stay visible.
        doc = Document(self.data)
        tex = doc.tree(t)
        self.assertIn('0 \\leq a', tex)
        self.assertIn('a \\leq 1', tex)
        self.assertNotIn('match_1', tex)

    def test_native_let_stays_inside_existential(self):
        t = logical_tree(self.declarations['nativeScope']['type'])
        self.assertEqual(t['body']['label'], 'There exists')
        self.assertEqual(t['body']['body']['kind'], 'let')
        self.assertEqual(t['body']['body']['bindings'][0]['value']['tex'], 'x + y')
        self.assertEqual(t['body']['body']['body']['expr']['tex'], 'z = x')

    def test_native_let_shadowing_keeps_references(self):
        t = logical_tree(self.declarations['nativeShadow']['type'])
        lets = [n for n in tree_nodes(t) if n['kind'] == 'let']
        names = [b['nameTex'] for n in [t] + lets for b in n['bindings']]
        self.assertEqual(len(set(names)), 3)
        self.assertEqual(lets[0]['bindings'][0]['value']['tex'], names[0] + ' + 1')
        self.assertEqual(lets[1]['bindings'][0]['value']['tex'], names[1] + ' + 1')
        self.assertEqual(lets[1]['body']['expr']['tex'], names[2] + ' = ' + names[2])

    def test_ckn_uses_native_record_lets(self):
        for d in self.ckn['declarations']:
            if d['kind'] != 'theorem':
                continue
            lets = [n for n in tree_nodes(logical_tree(d['type'])) if n['kind'] == 'let']
            self.assertEqual(len(lets), 1)
            bindings = [b for b in lets[0]['bindings'] if not b['isProp']]
            self.assertEqual([b['name'] for b in bindings], ['u', 'Dₓu', 'p', 'f'])
            self.assertEqual([b['field'] for b in bindings], ['u', 'Dxu', 'p', 'f'])

    def test_annotations_are_beside_the_declarations(self):
        s = (HERE/'examples/CKN.lean').read_text()
        self.assertEqual(s.count('@[tex "'), len(self.ckn['declarations']))
        self.assertEqual(len(re.findall(r'^@\[tex .*\n(?:def|abbrev|structure|theorem) ', s, re.M)),
                         len(self.ckn['declarations']))
        for removed in ['print_declaration', 'print_notation', 'print_binder', 'print_field']:
            self.assertNotIn(removed, s)
        tail = [line for line in s[s.index('end CKNChallenge'):].splitlines() if line.strip()]
        self.assertEqual(len(tail), 3)
        self.assertTrue(tail[1].startswith('#export_document '))
        self.assertTrue(tail[2].startswith('#export_document reference '))

    def test_core_has_no_domain_dependencies_or_name_switches(self):
        for path in [HERE/'LeanPrint/Registry.lean', HERE/'LeanPrint/Export.lean', HERE/'LeanPrint/Notation.lean', HERE/'LeanPrint/Source.lean', HERE/'Reference.lean', HERE/'document.py', HERE/'build.py']:
            contents = path.read_text()
            for forbidden in ['CKNChallenge', 'Mathlib.', 'PDETeX', 'MeasureTheory.', 'NSEData']:
                self.assertNotIn(forbidden, contents, str(path))
        self.assertNotIn('LeanTeX.Builtins', (HERE/'LeanPrint/Registry.lean').read_text())

    def test_heading_intro_reserves_measured_description_and_body_space(self):
        d = copy.deepcopy(self.declarations['nativeDefault'])
        d['doc'] = 'A multi-line mathematical description.'
        tex = Document(self.data).declaration(d, 1)
        self.assertIn(r'\PrintIntroduction{\PrintHeading', tex)
        self.assertIn(r'\PrintComment{A multi-line mathematical description.}', tex)
        from document import PREAMBLE
        self.assertIn(r'\dp\PrintMeasureBox+3\baselineskip', PREAMBLE)

    def test_unannotated_theorem_name_is_not_mathematical_notation(self):
        d = copy.deepcopy(self.declarations['alternating'])
        d['hasNotation'] = False
        tex = Document(self.data).declaration(d, 1)
        self.assertIn(r'\PrintIdentity{Lean}', tex)
        self.assertNotIn(r'\PrintIdentity{Notation}', tex)
        d['hasNotation'] = True
        d['nameTex'] = r'\mathcal T'
        self.assertIn(r'\PrintIdentity{Notation}', Document(self.data).declaration(d, 1))

    def test_description_precedes_identity_and_context(self):
        doc = Document(self.data)
        d = copy.deepcopy(self.declarations['nativeDefault'])
        d['doc'] = 'Description precedes identity.'
        tex = doc.declaration(d, 1)
        self.assertLess(tex.index(r'\PrintIdentity{Lean}'), tex.index(r'\PrintIdentity{Notation}'))
        self.assertLess(tex.index(r'\PrintComment'), tex.index(r'\PrintIdentity{Lean}'))
        self.assertLess(tex.index(r'\PrintIdentity{Notation}'), tex.index(r'\PrintRow{Parameters}'))
        self.assertNotIn(r'\PrintRow{Defines}', tex)
        self.assertNotIn(r'\PrintRow{Defined by}', tex)

    def test_documented_proposition_fields_use_lean_names(self):
        field = {'name': 'positive_definite', 'doc': 'A repetitive description.',
                 'isProp': True, 'type': {'kind': 'formula', 'tex': 'P'}}
        tex = Document(self.data).field(field)
        self.assertIn(r'\mdseries\sffamily positive\_definite', tex)
        self.assertNotIn('A repetitive description', tex)
        self.assertIn(r'\PrintAtomicField', tex)
        self.assertIn('P', tex)

    def test_literal_field_names_use_regular_sans_serif(self):
        d = copy.deepcopy(self.declarations['Parcel'])
        d['fields'][1]['name'] = 'lower_bound'
        d['fields'][1]['doc'] = ''
        tex = Document(self.data).declaration(d, 1)
        self.assertIn(r'\PrintAtomicField{\textcolor{leanname}{{\mdseries\sffamily lower\_bound}}}', tex)
        self.assertNotIn(r'\PrintPair{lower', tex)

    def test_default_layout_matches_scoped(self):
        original = Document(self.data)
        original.build()
        for layout in ('scoped',):
            variant = Document(self.data, layout=layout)
            variant.build()
            self.assertEqual(variant.formulas, original.formulas, layout)
            self.assertEqual(variant.used_fields, original.used_fields, layout)
            self.assertEqual(variant.used_declarations, original.used_declarations, layout)

    def test_scoped_layout_keeps_logic_in_body(self):
        tex = Document(self.data, layout='scoped').build()
        self.assertIn(r'\PrintLogicRow{For every}', tex)
        self.assertNotIn(r'\PrintRow{For every}', tex)
        self.assertNotIn(r'\PrintRow{Let}', tex)
        self.assertIn(r'\PrintRow{Parameters}', tex)
        self.assertIn(r'\begin{PrintScope}', tex)

    def test_membership_binder_uses_certified_identity(self):
        value = self.declarations['boundedMembership']['definition']['body']
        self.assertEqual(value['body']['type']['restrictsBinder'], value['id'])
        tree = logical_tree(value)
        self.assertEqual(tree['bindings'][0]['bindingTex'], value['body']['type']['tex'])
        self.assertEqual(tree['body']['kind'], 'formula')
        # Whole-block restriction: x,y remain real and only x is in s.
        different = logical_tree(self.declarations['differentMembershipBinder']['definition']['body'])
        self.assertIn('x,y', different['bindings'][0]['bindingTex'])
        self.assertIn(r'x \in s', different['bindings'][0]['bindingTex'])
        self.assertEqual(different['body']['kind'], 'formula')
        for name in ('dependentMembershipProof',):
            tree = logical_tree(self.declarations[name]['definition']['body'])
            self.assertEqual(tree['body']['kind'], 'scope', name)
            self.assertTrue(tree['body']['assumptions'], name)

    def test_structure_unpack_is_shared_across_fields(self):
        d = self.declarations['UnpackedBounds']
        self.assertEqual(d['parameters'][0]['nameTex'], '(a,b)')
        self.assertEqual([f['type']['tex'] for f in d['fields']], ['0 < a', r'a \leq b'])
        self.assertTrue(all(f['type']['kind'] != 'destructure' for f in d['fields']))

    def test_product_pattern_becomes_one_parameter(self):
        d = self.declarations['foldedProduct']['definition']
        self.assertEqual(len(d['parameters']), 1)
        self.assertEqual(d['parameters'][0]['nameTex'], '(a,b)')
        self.assertIn('(a,b)', d['lhs'])
        self.assertEqual(d['body']['tex'], 'a + b')
        self.assertNotIn(d['body']['kind'], ('let', 'destructure'))

    def test_product_pattern_keeps_unsafe_lets(self):
        for name in ('reusedProduct', 'dependentProduct', 'discardedProduct'):
            d = self.declarations[name]['definition']
            self.assertEqual(d['parameters'][0]['nameTex'], 'z', name)
            self.assertIn(d['body']['kind'], ('let', 'destructure'), name)

    def test_product_pattern_avoids_capture(self):
        d = self.declarations['shadowedProduct']['definition']
        self.assertNotEqual(d['parameters'][1]['nameTex'], '(a,b)')
        self.assertEqual(d['parameters'][0]['nameTex'], 'a')
        self.assertNotEqual(d['body']['tex'], 'a + b')

    def test_product_pattern_in_quantifiers(self):
        for name, label in [('universalProduct', 'For every'),
                            ('existentialProduct', 'There exists')]:
            tree = logical_tree(self.declarations[name]['type'])
            self.assertEqual(tree['label'], label)
            self.assertEqual(tree['bindings'][0]['nameTex'], '(a,b)')
            self.assertEqual(tree['body']['kind'], 'formula')

    def test_structure_patterns_retain_certified_and_dependent_types(self):
        certified = self.declarations['certifiedPattern']['type']
        self.assertEqual(certified['nameTex'], '(p,u)')
        self.assertEqual(certified['type']['tex'], r'\mathcal C')
        self.assertEqual(certified['body']['tex'], 'p = u')
        record = self.declarations['CertifiedPair']
        self.assertEqual([f['name'] for f in record['fields']],
                         ['first', 'second', 'certificate'])
        dependent = self.declarations['dependentPattern']['type']
        self.assertEqual(dependent['nameTex'], '(n,i)')
        self.assertEqual(dependent['type']['tex'], r'\mathcal D')
        self.assertEqual(self.declarations['DependentPayload']['fields'][1]['type']['tex'],
                         r'[\mathit{size}]')

    def test_pattern_can_fold_an_earlier_independent_binder(self):
        tree = logical_tree(self.declarations['earlierProduct']['type'])
        self.assertEqual([b['nameTex'] for b in tree['bindings']], ['(a,b)', 'c'])
        self.assertEqual(tree['body']['kind'], 'formula')

    def test_checked_coordinates_and_nested_grouping(self):
        for name, binder, body in [
                ('coordinatesTwo', '(x,y)', 'x + y'),
                ('coordinatesFour', '(a,b,c,d)', 'a + b + c + d'),
                ('coordinatesThree', '(x,y,z)', 'x + y + z'),
                ('coordinatesSpaceTime', '((x,y,z),t)', 'x + y + z + t')]:
            d = self.declarations[name]['definition']
            self.assertEqual(d['parameters'][0]['nameTex'], binder)
            self.assertIn(binder, d['lhs'])
            self.assertEqual(d['body']['tex'], body)
            self.assertNotIn(d['body']['kind'], ('let', 'destructure'))

    def test_coordinate_folding_rejects_loss_and_receiver_dependence(self):
        for name in ['lossyPattern', 'receiverDependentPattern', 'discardedCoordinate']:
            d = self.declarations[name]['definition']
            self.assertEqual(d['parameters'][0]['nameTex'], 'p')
            self.assertEqual(d['body']['kind'], 'destructure')

    def test_deterministic_document(self):
        self.assertEqual(Document(self.ckn).build(), Document(self.ckn).build())


if __name__ == '__main__':
    unittest.main()
