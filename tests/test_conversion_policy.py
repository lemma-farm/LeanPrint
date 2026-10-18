"""Exercise the converter policy boundary without compiling dependencies."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
from build import environment
from targets import PRESENTATION_POLICIES
from tests.test_article_spec import source_document


class ConversionPolicyTests(unittest.TestCase):
    def test_explicit_publication_policy(self):
        self.assertEqual(set(PRESENTATION_POLICIES), {'ckn-expressions', 'ckn-targets'})
        with tempfile.TemporaryDirectory(prefix='leanprint-policy-') as temporary:
            directory = Path(temporary)
            source = directory / 'source.json'
            output = directory / 'plan.json'
            policy = directory / 'policy.json'
            source.write_text(json.dumps(source_document()))
            command = ['lean', '--run', str(ROOT / 'scripts/Convert.lean'), str(source), str(output)]
            for selected in (None, PRESENTATION_POLICIES['ckn-expressions']):
                args = command
                if selected:
                    policy.write_text(json.dumps(selected))
                    args = [*command, str(policy)]
                result = subprocess.run(args, cwd=ROOT, env=environment(), capture_output=True, text=True)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                field = json.loads(output.read_text())['blocks'][0]['value']['fields'][0]
                self.assertEqual(field['presentation'],
                                 {'caption': 'positive', 'description': 'Explicit field explanation.'} if selected else
                                 {'caption': 'positive', 'description': ''})
                self.assertEqual(field['name'], 'positive')
                self.assertEqual(field['doc'], 'Explicit field explanation.')
            output.unlink()
            for invalid in ({'fieldDescriptions': 'invalid'}, {'fieldDescription': 'display'}):
                with self.subTest(invalid=invalid):
                    policy.write_text(json.dumps(invalid))
                    result = subprocess.run([*command, str(policy)], cwd=ROOT, env=environment(), capture_output=True, text=True)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn('invalid presentation policy', result.stderr)
                    self.assertFalse(output.exists())


if __name__ == '__main__':
    unittest.main()
