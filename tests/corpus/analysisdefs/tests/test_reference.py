"""Reference coverage and literal fidelity, independently of pretty rendering."""
import json
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / 'tools/leanprint'


class ReferenceExport(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.reference = json.loads((ROOT / 'output/pdf/ckn-reference.json').read_text())
        cls.pretty = json.loads((ROOT / 'output/pdf/ckn-expressions.json').read_text())
        cls.fixture = json.loads((ROOT / 'output/pdf/reference-tests.json').read_text())

    def test_a_b_c_in_both_modes(self):
        expected = {'CKNChallenge.epsilonRegularityL3', 'CKNChallenge.epsilonRegularityGradient',
                    'CKNChallenge.caffarelliKohnNirenberg'}
        for mode in (self.pretty, self.reference):
            self.assertEqual({d['name'] for d in mode['declarations'] if d['kind'] == 'theorem'}, expected)

    def test_reference_not_filtered_by_pretty_selection(self):
        self.assertEqual(len(self.reference['declarations']), 31)
        self.assertEqual(sum(d['kind'] == 'notation' for d in self.reference['declarations']), 11)
        self.assertIn('CKNChallenge.Rpar', {d['name'] for d in self.reference['declarations']})
        self.assertEqual(sum(d['kind'] == 'instance' for d in self.reference['declarations']), 2)

    def test_literal_fragments_and_source_order(self):
        source = (HERE / 'examples/CKN.lean').read_text()
        self.assertEqual(source, self.reference['source'])
        previous = 0
        for d in self.reference['declarations']:
            self.assertIn(d['source'], source)
            self.assertGreater(d['line'], previous)
            previous = d['line']
        self.assertEqual([d['label'] for d in self.reference['declarations']
                          if 'local infix' in d['source']], ['⊗ᵣ', '⋐'])

    def test_every_structure_field_retained(self):
        expected = {d['name'] + '.' + f['name'] for d in self.pretty['declarations']
                    for f in d.get('fields', [])}
        actual = {f['name'] for d in self.reference['declarations'] for f in d['fields']}
        self.assertEqual(expected, actual)
        self.assertEqual(len(actual), 22)
        self.assertIn('D_xu', [f['writtenAs'] for d in self.reference['declarations'] for f in d['fields']])

    def test_notation_preview_and_full_rhs(self):
        d = next(d for d in self.reference['declarations'] if 'local notation "Dₓ"' in d['source'])
        self.assertEqual(d['writtenAs'], r'\ensuremath{\operatorname{D}_x g (z)}')
        self.assertIn('fderiv ℝ (fun x : ℝ³ ↦ g (x, Prod.snd z)) (Prod.fst z)', d['source'])
        self.assertIn('time held fixed', d['doc'])

    def test_all_ckn_notations_have_previews(self):
        notations = [d for d in self.reference['declarations'] if d['kind'] == 'notation']
        self.assertEqual(len(notations), 11)
        for d in notations:
            self.assertTrue(d['writtenAs'].startswith(r'\ensuremath{'), d['label'])
            self.assertNotIn('#', d['writtenAs'], d['label'])
            self.assertTrue(d['doc'], d['label'])

    def test_default_literal_without_math_library(self):
        self.assertEqual((self.fixture['schema'], self.fixture['mode']), (1, 'reference'))
        self.assertEqual(len(self.fixture['declarations']), 8)
        self.assertTrue(all(not d['writtenAs'] for d in self.fixture['declarations']))
        packet = next(d for d in self.fixture['declarations'] if d['name'].endswith('.Packet'))
        self.assertEqual([f['name'].split('.')[-1] for f in packet['fields']], ['payload', 'process', 'valid'])
        self.assertIn('valid : payload.length < 100', packet['source'])

    def test_private_name_and_section_context(self):
        decls = {d['name']: d for d in self.fixture['declarations']}
        self.assertEqual(decls['ReferenceFixture.privateText']['leanType'], 'String')
        self.assertIn("<script>alert('literal')</script>", decls['ReferenceFixture.privateText']['source'])
        self.assertEqual(decls['ReferenceFixture.prefixed']['leanType'], 'String → String → String')
        self.assertIn('tag ++ s', decls['ReferenceFixture.prefixed']['source'])

    def test_reference_keeps_original_proof_placeholders(self):
        theorems = [d for d in self.reference['declarations'] if d['kind'] == 'theorem']
        self.assertEqual(len(theorems), 3)
        self.assertTrue(all('by sorry' in d['source'] for d in theorems))


if __name__ == '__main__':
    unittest.main()
