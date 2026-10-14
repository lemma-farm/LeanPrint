"""Short implications compact only when their actual typesetting fits."""
import copy
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from document import Document, PREAMBLE
from layouts import LAYOUTS


def implication(conclusion):
    return {'kind': 'scope', 'label': 'If', 'assumptions': True,
            'bindings': [{'type': {'tex': r'0 < \alpha'}, 'isProp': True}],
            'body': {'kind': 'formula', 'expr': {'tex': conclusion}}}


class CompactImplications(unittest.TestCase):
    def test_preserves_premise_conclusion_and_scoped_fallback(self):
        node = implication(r'\|u\| < \infty')
        original = copy.deepcopy(node)
        doc = Document({'schema': 2})
        tex = doc.tree(node)
        self.assertIn(r'\PrintCompactImplication{\PrintInline{0 < \alpha}}'
                      r'{\PrintValue{\|u\| < \infty}}', tex)
        self.assertIn(r'\PrintLogicRow{Assume that}', tex)
        self.assertIn(r'\begin{PrintScope}', tex)
        self.assertEqual(doc.formulas, [r'0 < \alpha', r'\|u\| < \infty'])
        self.assertEqual(node, original)

    def test_compound_conclusions_and_multiple_assumptions_stay_scoped(self):
        node = implication('P')
        node['bindings'].append({'type': {'tex': 'Q'}, 'isProp': True})
        self.assertNotIn(r'\PrintCompactImplication', Document({'schema': 2}).tree(node))
        node = implication('P')
        node['body'] = {'kind': 'group', 'role': 'sequence', 'label': 'All hold',
                        'children': [{'kind': 'formula', 'expr': {'tex': t}}
                                     for t in ['Q', 'R']]}
        self.assertNotIn(r'\PrintCompactImplication', Document({'schema': 2}).tree(node))

    def test_tex_measures_width_height_and_current_indentation(self):
        preamble = PREAMBLE.replace('PRESENTATION_PACKAGES', r'\usepackage{amsmath,amssymb}')
        source = preamble + LAYOUTS['scoped']['preamble'] + r'''
\newcommand{\PrintInline}[1]{\(#1\)}
\newcommand{\PrintValue}[1]{\(\displaystyle #1\)}
\newcommand{\PrintDisplay}[1]{\PrintValue{#1}}
\begin{document}
\renewcommand{\PrintLogicRow}[2]{\typeout{IMPLICATION-INLINE}\noindent #2\par}
\PrintCompactImplication{\PrintInline{0<\alpha}}{\PrintValue{\|u\|<\infty}}{\typeout{UNEXPECTED-SHORT}}
\PrintCompactImplication{\PrintInline{P}}{\rule{2\linewidth}{1ex}}{\typeout{IMPLICATION-WIDE}}
\PrintCompactImplication{\PrintInline{P}}{\rule{1em}{3\baselineskip}}{\typeout{IMPLICATION-TALL}}
\begin{minipage}{1cm}
\PrintCompactImplication{\PrintInline{0<\alpha}}{\PrintValue{\|u\|<\infty}}{\typeout{IMPLICATION-NARROW}}
\end{minipage}
\end{document}
'''
        with tempfile.TemporaryDirectory(prefix='leanprint-implications-') as td:
            path = Path(td) / 'implications.tex'
            path.write_text(source)
            run = subprocess.run(['pdflatex', '-interaction=nonstopmode', '-halt-on-error',
                                  str(path)], cwd=td, text=True, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT)
            self.assertEqual(run.returncode, 0, run.stdout[-3000:])
            self.assertEqual(run.stdout.count('IMPLICATION-INLINE'), 1)
            for fallback in ['WIDE', 'TALL', 'NARROW']:
                self.assertIn('IMPLICATION-' + fallback, run.stdout)
            self.assertNotIn('UNEXPECTED-SHORT', run.stdout)
            self.assertNotIn('Overfull', run.stdout)


if __name__ == '__main__':
    unittest.main()
