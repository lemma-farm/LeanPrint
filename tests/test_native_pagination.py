"""Physical native TeX regression for section/first-declaration pagination.

Run with LEANPRINT_NATIVE_COMMAND set to a JSON argv prefix for the production
Verso CLI. These focused cases are separate from the 25 frozen layout ports.
"""
from __future__ import annotations

from copy import deepcopy
import gzip
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
_layout_path = ROOT / "tests/test_legacy_layout.py"
_layout_spec = importlib.util.spec_from_file_location("leanprint_layout_fixtures", _layout_path)
if _layout_spec is None or _layout_spec.loader is None:
    raise RuntimeError(f"Cannot load held-out plan fixtures from {_layout_path}")
_layout = importlib.util.module_from_spec(_layout_spec)
_layout_spec.loader.exec_module(_layout)
SEED = _layout.SEED
single_declaration = _layout.single_declaration
canonical_rekey = _layout.canonical_rekey


class NativePaginationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        raw = os.environ.get("LEANPRINT_NATIVE_COMMAND")
        if raw is None:
            raise AssertionError("BLOCKED: LEANPRINT_NATIVE_COMMAND is required for native pagination")
        try:
            cls.command = json.loads(raw)
        except json.JSONDecodeError as exc:
            raise AssertionError("LEANPRINT_NATIVE_COMMAND must be JSON argv") from exc
        if not isinstance(cls.command, list) or not cls.command or not all(
                isinstance(arg, str) and arg for arg in cls.command):
            raise AssertionError("LEANPRINT_NATIVE_COMMAND must be a nonempty JSON argv array")
        if not SEED.is_file():
            raise AssertionError(f"BLOCKED: missing validated HeldOut plan {SEED}")
        cls.seed = json.loads(SEED.read_text(encoding="utf-8"))
        cls.scratch = tempfile.TemporaryDirectory(prefix="leanprint-native-pagination-")
        cls.addClassCleanup(cls.scratch.cleanup)
        cls.folder = Path(cls.scratch.name)

    def _plan(self, sentence: str, repeat: int) -> tuple[dict, str]:
        plan = single_declaration(self.seed)
        declaration = plan["blocks"][0]["value"]
        declaration["doc"] = sentence * repeat
        declaration["logicalEvidence"]["doc"] = declaration["doc"]
        title = declaration["title"]
        section = deepcopy(self.seed["blocks"][0])
        section["title"] = "Boundary section marker"
        section["children"] = plan["blocks"]
        plan["blocks"] = [section]
        return plan, title

    def _pages(self, plan: dict, case: str, fill: str, *, raw_text: bool = False) -> tuple[list[str], str]:
        folder = self.folder / case
        folder.mkdir()
        input_path = folder / "plan.json"
        input_path.write_text(json.dumps(plan, ensure_ascii=False), encoding="utf-8")
        native_tex = folder / "native.tex"
        result = subprocess.run(
            [*self.command, "render", str(input_path), "--format", "tex",
             "--output", str(native_tex)],
            cwd=ROOT, env=os.environ.copy(), capture_output=True, text=True,
            timeout=180, check=False)
        self.assertEqual(result.returncode, 0, result.stdout[-1000:] + result.stderr[-3000:])
        tex = native_tex.read_text(encoding="utf-8")
        self.assertIn(r"\KeepSectionFirst{", tex,
                      "Native section must bind its heading to the first emitted block")
        self.assertEqual(tex.count(r"\begin{document}"), 1)
        stressed = tex if fill == "0" else tex.replace(
            r"\begin{document}",
            "\\begin{document}\n" + rf"\vspace*{{{fill}\textheight}}", 1)
        source = folder / "stressed.tex"
        source.write_text(stressed, encoding="utf-8")
        latex = subprocess.run(
            ["lualatex", "-interaction=nonstopmode", "-halt-on-error",
             f"-output-directory={folder}", str(source)],
            cwd=ROOT, env=os.environ.copy(), capture_output=True, text=True,
            timeout=120, check=False)
        log_path = source.with_suffix(".log")
        log = log_path.read_text(encoding="utf-8", errors="replace") if log_path.is_file() else ""
        self.assertEqual(latex.returncode, 0,
                         latex.stdout[-2000:] + latex.stderr[-1000:] + log[-3000:])
        self.assertNotIn("Overfull", log)
        pdf = source.with_suffix(".pdf")
        self.assertTrue(pdf.read_bytes().startswith(b"%PDF-"))
        local_pdftext = ROOT / ".local/tex-runtime/usr/bin/pdftotext"
        extractor = str(local_pdftext) if local_pdftext.is_file() else "pdftotext"
        extracted = subprocess.run([extractor, "-raw" if raw_text else "-layout", str(pdf), "-"],
                                   capture_output=True, text=True, check=False,
                                   timeout=30)
        self.assertEqual(extracted.returncode, 0, extracted.stderr)
        return extracted.stdout.split("\f"), log

    def _assert_heading_with_title(self, pages: list[str], title: str) -> int:
        section_pages = [i for i, page in enumerate(pages)
                         if re.search(r"(?m)^\s*\d+\s+Boundary section marker\s*$", page)]
        title_pages = [i for i, page in enumerate(pages) if title in page]
        self.assertEqual(len(section_pages), 1, pages)
        self.assertEqual(len(title_pages), 1, pages)
        self.assertEqual(section_pages, title_pages,
                         "Section heading is orphaned from its first declaration title")
        return section_pages[0]

    def test_midpage_measured_first_declaration_stays_with_section(self) -> None:
        plan, title = self._plan(
            "The measured declaration explains a mathematical condition and continues "
            "with another checked clause. ", 24)
        pages, _ = self._pages(plan, "measured", "0.52")
        self._assert_heading_with_title(pages, title)

    def test_long_first_declaration_breaks_after_kept_heading(self) -> None:
        plan, title = self._plan(
            "The measured paragraph may continue naturally across the page while its "
            "declaration title stays with the section. ", 160)
        pages, _ = self._pages(plan, "long", "0.52")
        heading_page = self._assert_heading_with_title(pages, title)
        body_pages = [i for i, page in enumerate(pages)
                      if "The measured paragraph may continue" in page]
        self.assertGreaterEqual(len(body_pages), 2, "Long declaration did not paginate")
        self.assertEqual(body_pages[0], heading_page)

        plan, title = self._plan("A long mathematical scope may span pages. ", 1)
        declaration = plan["blocks"][0]["children"][0]["value"]
        declaration["displayBody"] = _layout.scope("For every",
            [_layout._binding(self.seed, 0, r"x\in\mathbb R", "long-x")],
            _layout.group(*[_layout.leaf(rf"\text{{Condition {i:03d}}}")
                            for i in range(100)]))
        plan["blocks"][0]["children"][0]["value"] = canonical_rekey(
            declaration, declaration["occurrenceKey"], plan["contractVersion"])
        pages, _ = self._pages(plan, "long-frame", "0.52")
        self._assert_heading_with_title(pages, title)
        text = "".join(pages)
        for i in range(100):
            self.assertEqual(text.count(f"Condition {i:03d}"), 1)

        for count in (16, 60):
            with self.subTest(leading_scopes=count):
                plan, title = self._plan("Nested introductions precede their first condition. ", 1)
                declaration = plan["blocks"][0]["children"][0]["value"]
                body = _layout.group(_layout.leaf(r"\text{First nested condition}"),
                                     _layout.leaf(r"\text{Last nested condition}"))
                for i in range(count):
                    body = _layout.scope("For every", [_layout._binding(self.seed, 0,
                        rf"x_{{{i}}}\in\mathbb R", f"nested-{i}")], body)
                declaration["displayBody"] = body
                plan["blocks"][0]["children"][0]["value"] = canonical_rekey(
                    declaration, declaration["occurrenceKey"], plan["contractVersion"])
                pages, _ = self._pages(plan, f"nested-{count}", "0.55")
                self._assert_heading_with_title(pages, title)
                text = "".join(pages)
                self.assertEqual(text.count("First nested condition"), 1)
                self.assertEqual(text.count("Last nested condition"), 1)

        plan, title = self._plan("An assumption keeps its first listed premise. ", 1)
        declaration = plan["blocks"][0]["children"][0]["value"]
        premise = _layout.group(_layout.leaf(r"\text{First assumption premise}"),
                                _layout.leaf("P"), label="")
        for i in range(12):
            premise = _layout.scope("For every", [_layout._binding(self.seed, 0,
                rf"x_{{{i}}}\in\mathbb R", f"assumption-{i}")], premise)
        declaration["displayBody"] = {
            "kind": "assumption", "label": "Assumption marker", "continuation": "then",
            "bindings": [_layout._binding(self.seed, 0, f"P_{i}", f"premise-{i}")
                         for i in range(2)],
            "premises": [premise, _layout.leaf("Q")],
            "body": _layout.leaf(r"\text{Assumption conclusion}")}
        plan["blocks"][0]["children"][0]["value"] = canonical_rekey(
            declaration, declaration["occurrenceKey"], plan["contractVersion"])
        pages, _ = self._pages(plan, "multi-premise", "0.55")
        self._assert_heading_with_title(pages, title)
        header_page = next(i for i, page in enumerate(pages) if "Assumption marker" in page)
        premise_page = next(i for i, page in enumerate(pages) if "First assumption premise" in page)
        self.assertEqual(header_page, premise_page)
        self.assertEqual("".join(pages).count("Assumption conclusion"), 1)

    def test_opening_page_heading_uses_first_section_mark(self) -> None:
        plan = single_declaration(self.seed)
        first = plan["blocks"][0]["value"]
        second = deepcopy(first)
        first["occurrenceKey"] = "document/0/section/0/HeldOut.sum_comm"
        second["occurrenceKey"] = "document/1/section/0/HeldOut.sum_comm"
        second["selectionKey"] = first["selectionKey"] + "/repeated"
        second["logicalEvidence"]["selectionKey"] = second["selectionKey"]
        first = canonical_rekey(first, first["occurrenceKey"], plan["contractVersion"])
        second = canonical_rekey(second, second["occurrenceKey"], plan["contractVersion"])
        sections = []
        for i, (title, declaration) in enumerate((("Opening section", first),
                                                   ("Following section", second))):
            section = deepcopy(self.seed["blocks"][0])
            section.update(id=f"heading-section-{i}", title=title,
                           children=[{"kind": "declaration", "value": declaration}])
            sections.append(section)
        plan["blocks"] = sections
        plan["coverage"]["selected"] = [
            {"key": d["selectionKey"], "declarationId": d["id"],
             "disposition": "render", "reason": None} for d in (first, second)]
        plan["coverage"]["rendered"] = [
            {"selectionKey": d["selectionKey"], "declarationId": d["id"],
             "occurrenceKey": d["occurrenceKey"]} for d in (first, second)]
        plan["coverage"]["counts"].update(selected=2, rendered=2)
        pages, _ = self._pages(plan, "opening-mark", "0")
        first_page = pages[0]
        self.assertIn("Opening section", first_page)
        self.assertIn("Following section", first_page)
        self.assertEqual(next(line.strip() for line in first_page.splitlines() if line.strip()),
                         "Opening section")

    def test_real_coarse_section_keeps_first_declaration(self) -> None:
        # The first two sections of the fresh Coarse Mathlib plan reproduce a
        # boundary where a nested KeepIfFits stranded "Reusable geometry" at
        # the foot of one page. Typography can change the boundary page; the
        # title must still travel with its first declaration.
        fixture = ROOT / "tests/fixtures/coarse-opening-plan.json.gz"
        plan = json.loads(gzip.decompress(fixture.read_bytes()))
        pages, _ = self._pages(plan, "coarse-opening", "0")
        title_page = next(i for i, page in enumerate(pages) if "Reusable geometry" in page)
        declaration_page = next(i for i, page in enumerate(pages) if "Open cubes" in page)
        self.assertEqual(title_page, declaration_page)

    def test_generated_code_operands_fit_mathematical_containers(self) -> None:
        # Real fallback operand from Navier's pressureCoefficient: ordinary
        # texttt in math makes the entire numerator an unbreakable box.
        source = ("NavierStokes.SlowExpansionResidual.previous "
                  "(fun j => NavierStokes.SlowExpansionResidual.omegaCoefficient h f j w) n")
        def code(text: str) -> dict:
            return {"kind": "fallback", "tex": rf"\LeanCode{{{text}}}", "generatedLean": text}

        cases = []
        for case, prefix, suffix in (("fraction", r"\frac{", "}{2} + x"),
                                     ("nested-fraction", r"\frac{1+\frac{", "}{2}}{3} + y"),
                                     ("script-fraction", r"x_{\frac{", "}{2}} + y")):
            cases.append((case, [
                {"kind": "text", "tex": prefix},
                {"kind": "reference", "target": {"id": "17", "declaration": None,
                 "bindingId": None, "occurrence": None},
                 "children": [{"kind": "group", "children": [code(source)]}]},
                {"kind": "text", "tex": suffix}], ("SlowExpansionResidual", "omegaCoefficient")))

        # Actual interval and Lift operands from the full Navier regression.
        cases.extend([
            ("custom-math", [{"kind": "fallback", "tex": r"\mathrm{VisibleMathMarker}",
                              "generatedLean": "MUST_NOT_DISPLAY_METADATA"}],
             ("VisibleMathMarker",)),
            ("custom-code", [{"kind": "fallback", "tex": r"\texttt{VisibleCodeMarker}",
                              "generatedLean": "MUST_NOT_DISPLAY_METADATA"}],
             ("VisibleCodeMarker",)),
            ("window", [
                r"I(F,\allowbreak \mathit{XR},\allowbreak s) := (",
                code("NavierStokes.ReservedPatches.left F XR s"), ",",
                code("NavierStokes.ReservedPatches.right F XR s"), ")"],
             ("ReservedPatches.left", "ReservedPatches.right")),
            ("lift", [r"Y(n,\allowbreak x) \in \operatorname{Lift}_{",
                code("NavierStokes.SlotColoring.nativeIndex h (label n l).1"), "}(",
                code("NavierStokes.PartitionedCovariance.slotSet h sys.radius vr vt (label n l)"), ")"],
             ("SlotColoring.nativeIndex", "PartitionedCovariance.slotSet")),
            ("boxed-interval", [
                r"E^+_{\gamma}(l,\allowbreak n) := \overline{\left\{\begin{aligned}"
                r"&x\in \mathbb R \times (\mathbb R \times \mathbb R) \times \mathbb R \times \mathbb R"
                r"\\&\bigm|\;\begin{aligned}&0 < \pi_1(\pi_1(\pi_2(x)))"
                r"\\&{}\land x \in \mathrm{potentialRectangleCarrier}(l,\allowbreak n)"
                r"\\&{}\land \mathrm{radialRatio}(x) \in [",
                code("NavierStokes.PrimaryTargetBounds.leftRadius "
                     "NavierStokes.CorrectionInitialization.ActualPrimary.nominal"), ",",
                code("NavierStokes.PrimaryTargetBounds.rightRadius "
                     "NavierStokes.CorrectionInitialization.ActualPrimary.nominal"),
                r"]\\&{}\land \mathrm{nativeQ}(l,\allowbreak n,\allowbreak x) \in "
                r"[{\frac{1}{2}}_{(\mathbb R)},2]\end{aligned}\end{aligned}\right\}}"],
             ("PrimaryTargetBounds.leftRadius", "PrimaryTargetBounds.rightRadius")),
        ])

        special_source = "α_<&>$\\{}^~#"
        special = {"kind": "fallback", "generatedLean": special_source,
                   "tex": r"\LeanCode{\char945{}\_<\&>\$\textbackslash{}\{\}"
                          r"\textasciicircum{}\textasciitilde{}\#}"}
        cases.extend([
            ("standalone-source", [special], (special_source,)),
            ("nested-source", [r"\frac{", special, "}{2}"], (special_source,)),
        ])

        def plain(fragment: dict) -> str:
            if "tex" in fragment:
                return fragment["tex"]
            return "".join(plain(child) for child in fragment["children"])

        for case, parts, expected in cases:
            with self.subTest(case=case):
                fragments = [{"kind": "text", "tex": part} if isinstance(part, str) else part
                             for part in parts]
                operand = _layout.formula("".join(plain(fragment) for fragment in fragments))
                operand["fragments"] = fragments
                if case == "standalone-source":
                    operand["leanFallback"] = special_source
                plan, title = self._plan("A generated code operand remains explicit. ", 1)
                declaration = plan["blocks"][0]["children"][0]["value"]
                declaration["displayBody"] = {"kind": "formula", "expr": operand}
                plan["blocks"][0]["children"][0]["value"] = canonical_rekey(
                    declaration, declaration["occurrenceKey"], plan["contractVersion"])
                plan["coverage"]["fallback"] = plan["coverage"]["rendered"]
                plan["coverage"]["rendered"] = []
                plan["coverage"]["counts"].update(rendered=0, fallback=1)
                plan["diagnostics"]["entries"].append({
                    "severity": "warning", "code": "presentation.fallback",
                    "message": "Explicit generated operand from the Navier regression.",
                    "selectionKey": declaration["selectionKey"],
                    "occurrenceKey": declaration["occurrenceKey"]})
                pages, _ = self._pages(plan, case + "-code", "0", raw_text=True)
                self._assert_heading_with_title(pages, title)
                text = "".join("".join(pages).split())
                for token in expected:
                    self.assertIn(token, text)
                self.assertNotIn("MUST_NOT_DISPLAY_METADATA", text)


if __name__ == "__main__":
    unittest.main()
