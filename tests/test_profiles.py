#!/usr/bin/env python3
"""Check scoped typed callbacks with only Lean and isolated temporary artifacts."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


class ProfileIsolationTest(unittest.TestCase):
    def test_scopes_imports_and_snapshots(self):
        # This is a handful of Lean-only test artifacts, not a copied project or
        # dependency tree. TemporaryDirectory removes it on success and failure.
        with tempfile.TemporaryDirectory(prefix="leanprint-profiles-") as scratch:
            env = dict(os.environ, LEAN_PATH=scratch)
            modules = ["LeanPrint.Hooks", "tests.profiles.Registry",
                       "tests.profiles.ProfileA", "tests.profiles.ProfileB",
                       "tests.profiles.Checks", "LeanTeX.Defs", "LeanTeX.Basic",
                       "LeanTeX.RuleSyntax", "LeanTeX.LatexChar", "LeanPrint.Registry",
                       "tests.profiles.AnnotationSnapshot"]
            for module in modules:
                path = Path(*module.split("."))
                output = Path(scratch) / path.with_suffix(".olean")
                output.parent.mkdir(parents=True, exist_ok=True)
                source_root = ROOT / "vendor" if module.startswith("LeanTeX.") else ROOT
                result = subprocess.run(
                    ["lean", "-o", str(output),
                     str(source_root / path.with_suffix(".lean"))],
                    cwd=ROOT, env=env, capture_output=True, text=True)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            result = subprocess.run(
                ["lean", "--run", "tests/profiles/ImportIsolation.lean"],
                cwd=ROOT, env=env, capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertIn("Profile isolation:", result.stdout)


if __name__ == "__main__":
    unittest.main()
