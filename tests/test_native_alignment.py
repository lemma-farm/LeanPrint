"""The browser's KaTeX compatibility projection must not change native TeX."""
from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from tests.test_legacy_layout import (SEED, ROOT, canonical_rekey, leaf,
                                      replace_single_declaration, single_declaration)


class NativeAlignmentTests(unittest.TestCase):
    def test_native_pdf_retains_top_alignment_option(self) -> None:
        raw = os.environ.get("LEANPRINT_NATIVE_COMMAND")
        if raw is None:
            self.skipTest("BLOCKED: LEANPRINT_NATIVE_COMMAND is required")
        command = json.loads(raw)
        self.assertIsInstance(command, list)
        self.assertTrue(command and all(isinstance(part, str) for part in command))
        seed = json.loads(SEED.read_text(encoding="utf-8"))
        plan = single_declaration(seed)
        formula = r"\begin{aligned}[t]&\sup f\\[5pt]&\text{over }u\end{aligned}"
        declaration = plan["blocks"][0]["value"]
        declaration["displayBody"] = leaf(formula)
        declaration["body"] = leaf(formula)
        declaration = canonical_rekey(declaration, declaration["occurrenceKey"],
                                      plan["contractVersion"])
        replace_single_declaration(plan, declaration)
        with tempfile.TemporaryDirectory(prefix="leanprint-native-alignment-") as scratch:
            folder = Path(scratch)
            source = folder / "plan.json"
            pdf = folder / "aligned.pdf"
            trace = folder / "aligned.trace.json"
            source.write_text(json.dumps(plan, ensure_ascii=False), encoding="utf-8")
            result = subprocess.run([*command, "render", str(source), "--format", "pdf",
                                     "--output", str(pdf), "--trace", str(trace),
                                     "--strict-layout"], cwd=ROOT, env=os.environ.copy(),
                                    capture_output=True, text=True, timeout=180)
            self.assertEqual(result.returncode, 0, result.stdout[-800:] + result.stderr[-2000:])
            self.assertIn(formula, pdf.with_suffix(".tex").read_text(encoding="utf-8"))
            events = json.loads(trace.read_text(encoding="utf-8"))
            self.assertIn(formula, [event["tex"] for event in events
                                    if event["kind"] == "formula"])
            extractor = ROOT / ".local/tex-runtime/usr/bin/pdftotext"
            result = subprocess.run([str(extractor if extractor.is_file() else "pdftotext"),
                                     "-layout", str(pdf), "-"], cwd=ROOT,
                                    env=os.environ.copy(), capture_output=True, text=True,
                                    timeout=30)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("sup", result.stdout)
            self.assertNotIn("[t]", result.stdout)


if __name__ == "__main__":
    unittest.main()
