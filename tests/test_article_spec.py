"""Production CLI boundaries for editorial planning versus physical settings.

Run with LEANPRINT_NATIVE_COMMAND set to the native Verso CLI JSON argv.
The tiny schema-2 input is independently specified; no Lean build is performed.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]


def source_document() -> dict:
    proposition = {"tex": "P", "logical": {"kind": "formula", "expr": {"tex": "P"}}}
    return {
        "schema": 2, "mode": "pretty", "title": "Specification fixture",
        "preamble": "", "glyphs": {}, "declarations": [{
            "name": "Specification.Parcel", "title": "Parcel", "kind": "structure",
            "section": "", "doc": "", "leanType": "Type", "hasSorry": False,
            "newPage": False, "htmlMacros": {}, "type": {"tex": "Type"},
            "parameters": [], "parents": [], "lhs": {"tex": "Parcel"},
            "fields": [{"name": "positive", "doc": "Explicit field explanation.",
                        "isProp": True, "type": proposition, "bindingTex": "P",
                        "parent": False}],
        }],
    }


class ArticleSpecificationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        raw = os.environ.get("LEANPRINT_NATIVE_COMMAND")
        if not raw:
            raise AssertionError("BLOCKED: LEANPRINT_NATIVE_COMMAND is required")
        cls.command = json.loads(raw)
        if not isinstance(cls.command, list) or not cls.command or not all(
                isinstance(arg, str) and arg for arg in cls.command):
            raise AssertionError("LEANPRINT_NATIVE_COMMAND must be a nonempty JSON argv array")
        cls.scratch = tempfile.TemporaryDirectory(prefix="leanprint-article-spec-")
        cls.addClassCleanup(cls.scratch.cleanup)
        cls.folder = Path(cls.scratch.name)
        cls.serial = 0

    def invoke(self, document: dict, specification: dict | None = None,
               *, success: bool = True) -> tuple[str, list[dict], str]:
        type(self).serial += 1
        folder = self.folder / str(self.serial)
        folder.mkdir()
        source, output, trace = (folder / name for name in ("source.json", "document.tex", "trace.json"))
        source.write_text(json.dumps(document), encoding="utf-8")
        command = [*self.command, "render", str(source), "--format", "tex",
                   "--output", str(output), "--trace", str(trace)]
        if specification is not None:
            spec = folder / "spec.json"
            spec.write_text(json.dumps(specification), encoding="utf-8")
            command += ["--spec", str(spec)]
        result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True,
                                env=os.environ.copy(), timeout=120)
        diagnostic = result.stdout + result.stderr
        if success:
            self.assertEqual(result.returncode, 0, diagnostic)
            return output.read_text(), json.loads(trace.read_text()), diagnostic
        self.assertNotEqual(result.returncode, 0, diagnostic)
        self.assertFalse(output.exists(), "Rejected settings must not produce a document")
        self.assertFalse(trace.exists(), "Rejected settings must not produce a success trace")
        return "", [], diagnostic

    def test_defaults_and_editorial_policy_preserve_mathematics(self):
        source = source_document()
        default, trace, _ = self.invoke(source)
        empty, empty_trace, _ = self.invoke(source, {})
        hidden, hidden_trace, _ = self.invoke(source, {
            "presentation": {"fieldDescriptions": "sourceOnly"}})
        shown, shown_trace, _ = self.invoke(source, {
            "presentation": {"fieldDescriptions": "display"}})
        self.assertEqual(default, empty)
        self.assertEqual(default, hidden)
        self.assertNotIn("Explicit field explanation.", hidden)
        self.assertEqual(shown.count("Explicit field explanation."), 1)
        self.assertEqual(trace, empty_trace)
        self.assertEqual(trace, hidden_trace)
        self.assertEqual(trace, shown_trace)
        self.assertEqual([event["tex"] for event in trace if event["kind"] == "formula"],
                         ["Parcel", "P"])

    def test_physical_settings_apply_to_saved_plans_without_replanning(self):
        seed = ROOT / "output/acceptance/heldout-plan.json"
        self.assertTrue(seed.is_file(), "Refresh the held-out plan before this test")
        plan = json.loads(seed.read_text())
        default, default_trace, _ = self.invoke(plan)
        restyled, trace, _ = self.invoke(plan, {
            "body": {"compactRows": False},
            "article": {"fontFamily": "dejavu", "bodySize": 12, "runningHeadings": False}})
        self.assertNotEqual(default, restyled)
        self.assertEqual(default_trace, trace)
        wrapped, wrapped_trace, _ = self.invoke(plan, {"body": {"wrapRows": True}})
        self.assertEqual(default_trace, wrapped_trace)
        self.assertIn(r"\PrintWrapped{", wrapped.split(r"\begin{document}", 1)[1])
        self.assertIn(r"\documentclass[12pt", restyled)
        body = restyled.split(r"\begin{document}", 1)[1]
        self.assertNotIn(r"\PrintMeasured{", body)
        for policy in ({}, {"fieldDescriptions": "sourceOnly"}, {"fieldDescriptions": "display"}):
            with self.subTest(policy=policy):
                _, _, diagnostic = self.invoke(plan, {"presentation": policy}, success=False)
                self.assertIn("existing plan", diagnostic)

    def test_unknown_or_invalid_settings_are_rejected(self):
        # Prove the command can load and render this source before treating
        # nonzero exits as rejection of bad settings rather than setup failure.
        self.invoke(source_document())
        invalid = [
            {"unknown": {}}, {"body": {"compactRow": True}},
            {"body": {"wrapRows": "yes"}},
            {"article": {"fontFamily": "unknown"}}, {"article": {"bodySize": 9}},
            {"article": {"runningHeadings": "yes"}},
            {"presentation": {"fieldDescriptions": "hide"}},
            {"presentation": {"unknown": "text"}}, {"body": None},
        ]
        for spec in invalid:
            with self.subTest(spec=spec):
                self.invoke(source_document(), spec, success=False)


if __name__ == "__main__":
    unittest.main()
