"""Check the production template against Jinja, a validation-only dependency.

Set LEANPRINT_TEMPLATE_COMMAND to JSON argv for the TeXTemplate.lean fixture.
Run with: uv run --with jinja2 python tests/test_tex_template.py
"""
import json
import os
from pathlib import Path
import subprocess
import unittest

from jinja2 import Environment, StrictUndefined


class TeXTemplateTests(unittest.TestCase):
    def test_actual_article_template_matches_jinja(self):
        command = json.loads(os.environ["LEANPRINT_TEMPLATE_COMMAND"])
        result = subprocess.run(command, cwd=Path(__file__).resolve().parents[1],
                                capture_output=True, text=True, check=True, timeout=120)
        case = json.loads(result.stdout)
        environment = Environment(autoescape=False, undefined=StrictUndefined,
                                  keep_trailing_newline=True)
        expected = environment.from_string(case["template"]).render(case["values"])
        self.assertEqual(case["output"], expected)
        for name, value in case["values"].items():
            with self.subTest(slot=name):
                self.assertIn(value, expected)


if __name__ == "__main__":
    unittest.main()
