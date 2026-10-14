"""Compile two real independent declaration fragments into one host PDF.

LEANPRINT_EMBEDDING_COMMAND is a JSON argv prefix running the optional Verso
tests/TeXEmbedding.lean fixture; this test appends its output TeX pathname.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


class NativeEmbeddingTests(unittest.TestCase):
    def test_independent_fragments_have_unique_labels_destinations_and_host_numbers(self) -> None:
        raw = os.environ.get("LEANPRINT_EMBEDDING_COMMAND")
        self.assertIsNotNone(raw, "BLOCKED: LEANPRINT_EMBEDDING_COMMAND is required")
        command = json.loads(raw)
        self.assertTrue(isinstance(command, list) and command and all(
            isinstance(arg, str) and arg for arg in command))
        with tempfile.TemporaryDirectory(prefix="leanprint-native-embedding-") as scratch:
            folder = Path(scratch)
            source = folder / "composed.tex"
            generated = subprocess.run([*command, str(source)], cwd=ROOT,
                                       capture_output=True, text=True, timeout=180)
            self.assertEqual(generated.returncode, 0, generated.stdout + generated.stderr)
            tex = source.read_text(encoding="utf-8")
            labels = re.findall(r"\\label\{(decl(?:-end)?:[^}]+)\}", tex)
            self.assertEqual(len(labels), 4)
            self.assertEqual(len(set(labels)), 4)
            for _ in range(2):
                latex = subprocess.run(
                    ["lualatex", "-interaction=nonstopmode", "-halt-on-error",
                     "-no-shell-escape",
                     f"-output-directory={folder}", str(source)], cwd=ROOT,
                    capture_output=True, text=True, timeout=120)
                self.assertEqual(latex.returncode, 0, latex.stdout[-5000:] + latex.stderr)
            log = source.with_suffix(".log").read_text(encoding="utf-8", errors="replace")
            for warning in ["multiply defined", "duplicate destination", "same identifier",
                            "destination with the same", "undefined references"]:
                self.assertNotIn(warning, log.lower())
            aux = source.with_suffix(".aux").read_text(encoding="utf-8")
            destinations = re.findall(
                r"\\newlabel\{(decl(?:-end)?:[^}]+)\}\{\{[^}]*\}\{[^}]*\}\{[^}]*\}\{([^}]+)\}", aux)
            self.assertEqual({label for label, _ in destinations}, set(labels), aux)
            self.assertEqual(len({target for _, target in destinations}), 4, aux)
            self.assertNotIn("Doc-Start", {target for _, target in destinations})
            extractor = ROOT / ".local/tex-runtime/usr/bin/pdftotext"
            extracted = subprocess.run(
                [str(extractor) if extractor.is_file() else "pdftotext", "-layout",
                 str(source.with_suffix(".pdf")), "-"],
                capture_output=True, text=True, timeout=30)
            self.assertEqual(extracted.returncode, 0, extracted.stderr)
            for number, title in [("01", "Left theorem"), ("02", "Right theorem"),
                                  ("4", "Left section"), ("5", "Right section")]:
                self.assertRegex(extracted.stdout, rf"\b{number}\s+{title}\b")


if __name__ == "__main__":
    unittest.main()
