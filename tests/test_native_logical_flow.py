"""Physical regressions for real mathematical lists and their page boundaries."""
from __future__ import annotations

import gzip
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest
import xml.etree.ElementTree as ET

from tests.test_legacy_layout import (ROOT, SEED, _binding, canonical_rekey, group, leaf,
                                      replace_single_declaration, scope, single_declaration)


class NativeLogicalFlowTests(unittest.TestCase):
    def setUp(self) -> None:
        raw = os.environ.get("LEANPRINT_NATIVE_COMMAND")
        if raw is None:
            self.skipTest("BLOCKED: LEANPRINT_NATIVE_COMMAND is required")
        self.command = json.loads(raw)
        self.scratch = tempfile.TemporaryDirectory(prefix="leanprint-logical-flow-")
        self.addCleanup(self.scratch.cleanup)
        self.folder = Path(self.scratch.name)

    def _native_tex(self, plan: dict) -> str:
        source = self.folder / "plan.json"
        output = self.folder / "native.tex"
        source.write_text(json.dumps(plan, ensure_ascii=False), encoding="utf-8")
        result = subprocess.run([*self.command, "render", str(source), "--format", "tex",
                                 "--output", str(output)], cwd=ROOT, capture_output=True,
                                text=True, timeout=180)
        self.assertEqual(result.returncode, 0, result.stdout[-1000:] + result.stderr[-2000:])
        return output.read_text(encoding="utf-8")

    def _pdf_words(self, tex: str) -> tuple[list[dict], list[str]]:
        source = self.folder / "flow.tex"
        source.write_text(tex, encoding="utf-8")
        result = subprocess.run(["lualatex", "-interaction=nonstopmode", "-halt-on-error",
                                 f"-output-directory={self.folder}", str(source)], cwd=ROOT,
                                capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, 0, result.stdout[-3000:] + result.stderr[-1000:])
        self.assertNotIn("Overfull", source.with_suffix(".log").read_text())
        extractor = ROOT / ".local/tex-runtime/usr/bin/pdftotext"
        command = str(extractor if extractor.is_file() else "pdftotext")
        result = subprocess.run([command, "-bbox-layout", str(source.with_suffix(".pdf")), "-"],
                                capture_output=True, text=True, check=True, timeout=30)
        xml = ET.fromstring(re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f]", "", result.stdout))
        words, pages = [], []
        for number, page in enumerate(xml.findall(".//{*}page")):
            page_words = page.findall(".//{*}word")
            pages.append(" ".join(word.text or "" for word in page_words))
            words.extend(dict(word.attrib, text=word.text or "", page=number) for word in page_words)
        return words, pages

    def test_real_kuhn_simplex_has_uniform_compact_condition_spacing(self) -> None:
        plan = json.loads(gzip.decompress((ROOT / "tests/fixtures/coarse-opening-plan.json.gz").read_bytes()))
        tex = self._native_tex(plan)
        preamble, body = tex.split(r"\begin{document}", 1)
        identity = body.index(r"\textsf{openKuhnSimplex}")
        start = body.rfind(r"\KeepIfFits{", 0, identity)
        self.assertGreaterEqual(start, 0)
        # This real corpus fixture ends with openKuhnSimplex. Isolate it
        # so each measured marker belongs to one of its three conditions.
        words, _ = self._pdf_words(preamble + r"\begin{document}" + body[start:])
        bullets = sorted((word for word in words if word["text"] == "•"),
                         key=lambda word: float(word["yMin"]))
        self.assertEqual(len(bullets), 3)
        self.assertTrue(any(word["text"] == "hold:" for word in words),
                        "The real comprehension's condition introduction needs its terminal colon")
        gaps = [float(b["yMin"]) - float(a["yMin"]) for a, b in zip(bullets, bullets[1:])]
        self.assertLess(max(gaps) - min(gaps), 1, "Atomic and quantified conditions need the same rhythm")
        self.assertGreater(min(gaps), 14, "A condition must retain an ordinary mathematical line height")
        self.assertLess(max(gaps), 18, "Quantified conditions must not add a blank line")

    def test_group_introduction_stays_with_first_condition_inside_a_scope(self) -> None:
        plan = single_declaration(json.loads(SEED.read_text(encoding="utf-8")))
        declaration = plan["blocks"][0]["value"]
        declaration["displayBody"] = group(leaf(r"\mathrm{FirstMarker}"), leaf("Q"), label="HeadingMarker")
        declaration["body"] = declaration["displayBody"]
        declaration = canonical_rekey(declaration, declaration["occurrenceKey"], plan["contractVersion"])
        replace_single_declaration(plan, declaration)
        tex = self._native_tex(plan)
        preamble, body = tex.split(r"\begin{document}", 1)
        start = body.index(r"\PrintLogicRow{HeadingMarker}")
        end = body.index(r"\end{PrintConditions}", start) + len(r"\end{PrintConditions}")
        fragment = body[start:end]
        self._assert_fragment_boundaries(preamble, fragment)

    def test_nested_scope_introduction_stays_with_its_unlabelled_list(self) -> None:
        seed = json.loads(SEED.read_text(encoding="utf-8"))
        plan = single_declaration(seed)
        declaration = plan["blocks"][0]["value"]
        declaration["displayBody"] = scope("HeadingMarker", [
            _binding(seed, 0, r"x\in X", "scope-x")],
            group(leaf(r"\mathrm{FirstMarker}"), leaf("Q"), label=""))
        declaration["body"] = declaration["displayBody"]
        declaration = canonical_rekey(declaration, declaration["occurrenceKey"], plan["contractVersion"])
        replace_single_declaration(plan, declaration)
        tex = self._native_tex(plan)
        preamble, body = tex.split(r"\begin{document}", 1)
        heading = body.index(r"\PrintLogicRow{HeadingMarker}")
        start = body.rfind(r"\PrintScopeNeedspace", 0, heading)
        self.assertGreaterEqual(start, 0)
        end = body.index(r"\end{PrintScope}", heading) + len(r"\end{PrintScope}")
        self._assert_fragment_boundaries(preamble, body[start:end])

    def test_joined_moment_introduction_fits_or_expands_with_its_list(self) -> None:
        seed = json.loads(SEED.read_text(encoding="utf-8"))
        plan = single_declaration(seed)
        declaration = plan["blocks"][0]["value"]
        declaration["title"] = declaration["logicalEvidence"]["title"] = "Moments"
        declaration["doc"] = declaration["logicalEvidence"]["doc"] = ""
        constant = _binding(seed, 0, r"C\geq1", "moment-C")
        epsilon = _binding(seed, 1, r"\varepsilon\in\mathbb R", "moment-epsilon")
        declaration["displayBody"] = scope("There exists", [constant],
            scope("For every", [epsilon], group(leaf(r"a(\varepsilon)\leq C"),
                leaf(r"b(\varepsilon)\leq C"), label=""), continuation="the following hold"),
            continuation="such that", join=True)
        declaration["body"] = declaration["displayBody"]
        declaration = canonical_rekey(declaration, declaration["occurrenceKey"], plan["contractVersion"])
        replace_single_declaration(plan, declaration)
        tex = self._native_tex(plan)
        wide, _ = self._pdf_words(tex)
        there = next(word for word in wide if word["text"] == "There")
        every = next(word for word in wide if word["text"] == "for")
        following = next(word for word in wide if word["text"] == "following")
        self.assertLess(abs(float(there["yMin"]) - float(every["yMin"])), 1)
        self.assertLess(abs(float(there["yMin"]) - float(following["yMin"])), 1)
        self.assertTrue(any(word["text"] == "hold:" for word in wide))
        bullets = [word for word in wide if word["text"] == "•"]
        self.assertEqual(len(bullets), 2)
        self.assertGreater(min(float(word["yMin"]) for word in bullets), float(there["yMax"]))
        narrow_tex = tex.replace(r"\begin{document}",
            r"\begin{document}\begingroup\hsize=180pt\linewidth=180pt\relax", 1).replace(
                r"\end{document}", r"\endgroup\end{document}")
        narrow, _ = self._pdf_words(narrow_tex)
        there = next(word for word in narrow if word["text"] == "There")
        every = next(word for word in narrow if word["text"] == "For")
        self.assertGreater(float(every["yMin"]) - float(there["yMin"]), 4)
        self.assertTrue(any(word["text"] == "hold:" for word in narrow),
                        "The expanded quantified introduction must retain its terminal colon")
        self.assertEqual(len([word for word in narrow if word["text"] == "•"]), 2)

    def _assert_fragment_boundaries(self, preamble: str, fragment: str) -> None:
        cases = []
        # Sweep the remaining page space: a list's own start penalty used to
        # override a preceding nobreak and strand its introduction.
        for number in range(25):
            cases.append(rf"\clearpage\vspace*{{{.72 + number * .01:.2f}\textheight}}" + "\n"
                         r"\PrintLogicRow{Start}{\(x\in X\)}\nobreak\begin{PrintScope}" + "\n"
                         r"\PrintLogicRow{Before}{}" + "\n" +
                         fragment.replace("HeadingMarker", f"Heading{number}X").replace(
                             "FirstMarker", f"First{number}X") + "\n" + r"\end{PrintScope}")
        _, pages = self._pdf_words(preamble + r"\begin{document}" + "\n" +
                                   "\n".join(cases) + "\n" + r"\end{document}")
        for number in range(25):
            heading = [i for i, page in enumerate(pages) if f"Heading{number}X" in page]
            condition = [i for i, page in enumerate(pages) if f"First{number}X" in page]
            self.assertEqual(len(heading), 1)
            self.assertEqual(heading, condition, "Logical introduction was orphaned above its list")


if __name__ == "__main__":
    unittest.main()
