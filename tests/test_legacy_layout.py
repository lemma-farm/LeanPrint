"""Ports of the 25 frozen Python TeX/PDF layout assertions.

The input is a validated schema-3 plan. Variants change only authored prose or
the renderer-facing logical presentation. They keep original Lean evidence and
never interpret a connective. Set LEANPRINT_NATIVE_COMMAND to a JSON argv
prefix such as ["lean", "--run", ".../packages/verso/Main.lean"] to exercise
the production Verso renderer. LEANPRINT_LAYOUT_ORACLE=1 runs the independent
Python prototype for developing these assertions; it is not native evidence.

The old macro names need not survive, but their editorial and physical behavior
must: redundant field descriptions stay out of the mathematical view, short
fields share a line, tall/long alternatives expand, and compound siblings remain
separated. Scope order and formula consumption are checked independently of
the chosen physical layout. Prose normalization, code break opportunities and
continuation headings retain the frozen intent. Tests inspect actual PDF text
and coordinates where TeX validity alone cannot establish these properties.
"""
from __future__ import annotations

from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
import xml.etree.ElementTree as ET


ROOT = Path(__file__).resolve().parents[1]
MIGRATION = ROOT / "tests/corpus/python_migration.json"
SEED = ROOT / "output/acceptance/heldout-plan.json"


def formula(tex: str) -> dict:
    return {"tex": tex, "source": None, "references": [], "provenance":
            {"legacy": {"description": "independent layout stress operand"}},
            "leanFallback": None, "fragments": [], "evidence": None,
            "equation": None, "display": False}


def leaf(tex: str) -> dict:
    return {"kind": "formula", "expr": formula(tex)}


def group(*values: dict, label: str = "All hold", role: str = "sequence") -> dict:
    return {"kind": "group", "role": role, "label": label, "children": list(values)}


def rekey(value, path: str):
    """Reproduce Core.Plan's structural node keys after a synthetic layout edit."""
    if isinstance(value, list):
        return [rekey(child, f"{path}/{i}") for i, child in enumerate(value)]
    if not isinstance(value, dict):
        return value
    protected = {"evidence", "logicalEvidence", "originalBinding", "provenance", "source"}
    result = {key: child if key in protected else rekey(child, path + "/" + key)
              for key, child in value.items()}
    if "kind" in value or "tex" in value:
        result["nodeKey"] = path
    return result


def canonical_rekey(value: dict, path: str, contract_version: int) -> dict:
    result = rekey(value, path)
    if contract_version >= 2:
        def strip_fragment_keys(node, inside_fragments: bool = False):
            if isinstance(node, list):
                for item in node:
                    strip_fragment_keys(item, inside_fragments)
            elif isinstance(node, dict):
                if inside_fragments:
                    node.pop("nodeKey", None)
                for key, item in node.items():
                    strip_fragment_keys(item, inside_fragments or key == "fragments")
        strip_fragment_keys(result)
    return result


def declaration_blocks(blocks: list[dict]):
    for block in blocks:
        if block["kind"] == "declaration":
            yield block["value"]
        else:
            yield from declaration_blocks(block.get("children", []))


def seed_declarations(seed: dict) -> list[dict]:
    """Derive v2's index from its ordered blocks; check v1 duplication."""
    declarations = list(declaration_blocks(seed["blocks"]))
    if seed["contractVersion"] == 1:
        if seed.get("declarations") != declarations:
            raise AssertionError("Held-out v1 index differs from its blocks")
    elif seed["contractVersion"] in (2, 3):
        if "declarations" in seed:
            raise AssertionError("Held-out plan contains duplicate declarations")
    else:
        raise AssertionError("Held-out seed has an unknown plan contract")
    return declarations


def replace_single_declaration(plan: dict, declaration: dict) -> None:
    plan["blocks"] = [{"kind": "declaration", "value": declaration}]
    if plan["contractVersion"] == 1:
        plan["declarations"] = [declaration]
    else:
        plan.pop("declarations", None)


def single_declaration(seed: dict, kind: str = "theorem") -> dict:
    candidates = [d for d in seed_declarations(seed) if d["kind"] == kind and
                  (kind != "theorem" or d["id"] == "HeldOut.sum_comm")]
    if not candidates:
        raise AssertionError(f"Held-out seed lacks {kind} declaration")
    d = deepcopy(candidates[0])
    if kind == "theorem":
        d["displayBody"] = leaf("a = a")
        d["body"] = leaf("a = a")
        d["signature"] = None
        d["logicalEvidence"]["signature"] = None
        if seed["contractVersion"] >= 3:
            d["introduction"] = {"signature": None, "lead": None, "label": ""}
    d = canonical_rekey(d, d["occurrenceKey"], seed["contractVersion"])
    entry = {"selectionKey": d["selectionKey"], "declarationId": d["id"],
             "occurrenceKey": d["occurrenceKey"]}
    plan = deepcopy(seed)
    plan["title"] = "Frozen layout regression ports"
    replace_single_declaration(plan, d)
    plan["diagnostics"] = {"version": 1, "entries": []}
    plan["coverage"] = {"version": 1, "selectionKnown": True,
                        "selected": [{"key": d["selectionKey"],
                                      "declarationId": d["id"], "disposition": "render",
                                      "reason": None}],
                        "rendered": [entry], "fallback": [], "unavailable": [],
                        "omitted": [], "accountingComplete": True,
                        "counts": {"selected": 1, "rendered": 1, "fallback": 0,
                                   "unavailable": 0, "omitted": 0}}
    return plan


def _binding(seed: dict, number: int, tex: str, ident: str) -> dict:
    source_decl = next(d for d in seed_declarations(seed)
                       if d["id"] == "HeldOut.sum_comm" and d["kind"] == "theorem")
    source = source_decl["displayBody"]["bindings"][number]
    b = deepcopy(source)
    b["id"] = ident
    b["originalBinding"]["id"] = ident
    b["tex"] = tex
    b["formula"] = formula(tex)
    b["originalBinding"]["display"] = formula(tex)
    for key in ("type",):
        b["originalBinding"][key]["fragments"] = []
        b["originalBinding"][key]["references"] = []
    return b


def scope(label: str, bindings: list[dict], body: dict, *, continuation: str = "",
          join: bool = False, compact: bool = False) -> dict:
    return {"kind": "scope", "label": label, "assumptions": label == "Assume that",
            "bindings": bindings, "continuation": continuation, "body": body,
            "compactBody": compact, "joinNextScope": join}


class LegacyLayoutPorts(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        migration = json.loads(MIGRATION.read_text(encoding="utf-8"))
        rows = [r for r in migration["rows"] if r.get("assertionCategory") == "tex-layout"]
        if len(rows) != 25:
            raise AssertionError(f"Expected 25 frozen TeX layout cases; found {len(rows)}")
        named = {r["originalTest"] for r in rows}
        implemented = {name for name in dir(cls) if name.startswith("test_") and
                       name != "test_exact_frozen_inventory"}
        if named != implemented:
            raise AssertionError(f"Frozen layout cases without one-to-one ports: {named ^ implemented}")
        if not SEED.is_file():
            raise unittest.SkipTest(f"BLOCKED: missing validated seed plan {SEED}")
        cls.seed = json.loads(SEED.read_text(encoding="utf-8"))
        if cls.seed.get("schema") != 3 or cls.seed.get("contractVersion") not in (1, 2, 3):
            raise AssertionError("Held-out seed has a stale plan contract")
        seed_declarations(cls.seed)
        raw = os.environ.get("LEANPRINT_NATIVE_COMMAND")
        cls.native = json.loads(raw) if raw else None
        cls.oracle = os.environ.get("LEANPRINT_LAYOUT_ORACLE") == "1"
        if not cls.native and not cls.oracle:
            raise unittest.SkipTest("BLOCKED: set LEANPRINT_NATIVE_COMMAND for native Verso layout ports")
        if cls.native and (not isinstance(cls.native, list) or not all(isinstance(x, str) for x in cls.native)):
            raise AssertionError("LEANPRINT_NATIVE_COMMAND must be a JSON string argv array")
        cls.scratch = tempfile.TemporaryDirectory(prefix="leanprint-layout-ports-")
        cls.addClassCleanup(cls.scratch.cleanup)
        cls.folder = Path(cls.scratch.name)
        cls.cache = {}

    def make(self, *, kind: str = "theorem", doc: str | None = None,
             display: dict | None = None) -> dict:
        plan = single_declaration(self.seed, kind)
        d = plan["blocks"][0]["value"]
        if doc is not None:
            d["doc"] = doc
            d["logicalEvidence"]["doc"] = doc
        if display is not None:
            d["displayBody"] = display
            d["body"] = display
        d = canonical_rekey(d, d["occurrenceKey"], plan["contractVersion"])
        replace_single_declaration(plan, d)
        return plan

    def render(self, plan: dict, pdf: bool = False) -> tuple[str, list[dict], str, bytes]:
        key = hashlib.sha256(json.dumps(plan, ensure_ascii=False, sort_keys=True).encode()).hexdigest()
        slot = self.cache.get((key, pdf))
        if slot is not None:
            return slot
        if self.native:
            directory = self.folder / key[:16]
            directory.mkdir(exist_ok=True)
            input_path = directory / "plan.json"
            input_path.write_text(json.dumps(plan, ensure_ascii=False), encoding="utf-8")
            output = directory / ("document.pdf" if pdf else "document.tex")
            trace = directory / "trace.json"
            command = [*self.native, "render", str(input_path), "--format",
                       "pdf" if pdf else "tex", "--output", str(output),
                       "--trace", str(trace)]
            if pdf:
                command.append("--strict-layout")
            result = subprocess.run(command, cwd=ROOT, env=os.environ.copy(),
                                    text=True, capture_output=True, timeout=180)
            log_path = output.with_suffix(".log")
            log_tail = (log_path.read_text(encoding="utf-8", errors="replace")[-6000:]
                        if pdf and log_path.is_file() else "<no TeX log was written>")
            self.assertEqual(result.returncode, 0,
                             f"Native command failed: {result.stdout[-1000:]}\n"
                             f"{result.stderr[-2000:]}\nTeX log ({log_path}):\n{log_tail}")
            tex_path = output.with_suffix(".tex") if pdf else output
            tex = tex_path.read_text(encoding="utf-8")
            events = json.loads(trace.read_text(encoding="utf-8"))
            log = output.with_suffix(".log").read_text(encoding="utf-8") if pdf else ""
            binary = output.read_bytes() if pdf else b""
        else:
            sys.path.insert(0, str(ROOT / "python"))
            from leanprint.render_tex import render_tex_with_trace
            tex, events = render_tex_with_trace(plan)
            log, binary = "", b""
        slot = tex, events, log, binary
        self.cache[(key, pdf)] = slot
        return slot

    def pdf_text(self, binary: bytes, *, bbox: bool = False) -> str:
        path = self.folder / (hashlib.sha256(binary).hexdigest()[:20] + '.pdf')
        if not path.exists():
            path.write_bytes(binary)
        local = ROOT / '.local/tex-runtime/usr/bin/pdftotext'
        extractor = str(local) if local.is_file() else 'pdftotext'
        result = subprocess.run([extractor, '-bbox' if bbox else '-layout', str(path), '-'],
                                capture_output=True, text=True, timeout=30)
        self.assertEqual(result.returncode, 0, result.stderr)
        return result.stdout

    def pdf_words(self, binary: bytes) -> list[dict]:
        document = ET.fromstring(self.pdf_text(binary, bbox=True))
        return [{**word.attrib, 'text': ''.join(word.itertext())}
                for word in document.iter() if word.tag.rsplit('}', 1)[-1] == 'word']

    def test_pdf_consumes_exported_layout_without_reconstructing_it(self):
        p = self.make(display=group(leaf("a \\le b \\le c"), leaf("P")))
        tex, trace, _, pdf = self.render(p, pdf=True)
        self.assertIn(r"a \le b \le c", tex)
        self.assertEqual([e["tex"] for e in trace if e["kind"] == "formula"],
                         [r"a \le b \le c", "P"])
        if self.native:
            self.assertEqual(sum(w["text"] == "P" for w in self.pdf_words(pdf)), 1)
        self.assertNotIn(r"a = a", tex)
        self.assertEqual([e["kind"] for e in trace if e["kind"] in {"group", "formula"}],
                         ["group", "formula", "formula"])

    def test_explicit_inline_math_and_escaped_prose(self):
        tex, _, _, _ = self.render(self.make(doc=r"An a_b & 50% bound: $A \succ 0$ and $x_{i}^2$."))
        self.assertIn(r"a\_b \& 50\%", tex)
        self.assertIn(r"$A \succ 0$", tex)
        self.assertIn(r"$x_{i}^2$", tex)

    def test_backticks_keep_math_delimiters_literal(self):
        tex, _, _, _ = self.render(self.make(doc=r"Write `$x_1$` or `$$x$$`; then $x$."))
        self.assertIn(r"\texttt{\$x\_\allowbreak{}1\$}", tex)
        self.assertIn(r"\texttt{\$\$x\$\$}", tex)
        self.assertIn("then $x$", tex)
        tex, _, _, _ = self.render(self.make(doc='Use `Namespace.long_name` and `two\n words`.'))
        self.assertIn(r'\texttt{Namespace.\allowbreak{}long\_\allowbreak{}name}', tex)
        self.assertIn(r'\texttt{two words}', tex)

    def test_multiline_display_math_preserves_whitespace(self):
        math = "$$\\begin{aligned}\n x &= 1 \\\\\n y &= 2 % keep newline\n\\end{aligned}$$"
        tex, _, _, _ = self.render(self.make(
            doc='  First   paragraph.\n\nFormula: ' + math + '\n  More prose.  '))
        self.assertIn('First paragraph.\n\nFormula: ' + math + ' More prose.', tex)
        self.assertNotIn('First   paragraph', tex)

    def test_multiline_inline_math_preserves_whitespace(self):
        math = "$x % explanation\n  + y$"
        tex, _, _, _ = self.render(self.make(doc="Sum: " + math))
        self.assertIn(math, tex)

    def test_unmatched_or_escaped_dollars_remain_prose(self):
        tex, _, _, _ = self.render(self.make(doc=r"Cost $5; incomplete $$x. Literal \$7."))
        self.assertIn(r"Cost \$5; incomplete \$\$x", tex)
        self.assertIn(r"\textbackslash{}\$7", tex)

    def test_math_is_never_inferred_from_prose(self):
        tex, _, _, _ = self.render(self.make(doc=r"a_b and \frac{1}{2}"))
        self.assertIn(r"a\_b and \textbackslash{}frac\{1\}\{2\}", tex)

    def test_consecutive_scopes_share_a_frame(self):
        outer = _binding(self.seed, 0, r"x : \mathbb N", "outer-x")
        inner = _binding(self.seed, 1, r"y : \mathbb N", "inner-y")
        tree = scope("For every", [outer], scope("There exists", [inner], leaf("x = y")), join=True)
        plan = self.make(display=tree)
        tex, trace, _, pdf = self.render(plan, pdf=True)
        scopes = [e for e in trace if e["kind"] == "scope"]
        self.assertEqual([e["label"] for e in scopes], ["For every", "There exists"])
        self.assertEqual([e["binderIds"] for e in scopes], [["outer-x"], ["inner-y"]])
        self.assertEqual([e["tex"] for e in trace if e["kind"] == "formula"],
                         [outer["tex"], inner["tex"], "x = y"])
        self.assertIn(r"\PrintMeasured{", tex)
        self.assertIn(r"\PrintLogicRow{For every}", tex)
        self.assertIn(r"\PrintLogicRow{There exists}", tex)
        if self.native:
            wide = self.pdf_text(pdf)
            self.assertRegex(wide, r"For every[^\n]*;\s*there exists")
            self.assertEqual(wide.count("For every"), 1)
            self.assertEqual(wide.count("there exists"), 1)
            narrow = deepcopy(plan)
            narrow["assets"]["texPreamble"] += r"\geometry{left=36mm,right=139mm}"
            _, narrow_trace, _, narrow_pdf = self.render(narrow, pdf=True)
            self.assertEqual(trace, narrow_trace,
                             "Measuring a different width must not consume a scope twice")
            text = self.pdf_text(narrow_pdf)
            self.assertNotRegex(text, r"For every[^\n]*There exists")
            self.assertEqual(text.count("For every"), 1)
            self.assertEqual(text.count("There exists"), 1)
            words = self.pdf_words(narrow_pdf)
            heading = next(w for w in words if w["text"] == "Frozen")
            for label in ("For", "There"):
                shown = [w for w in words if w["text"] == label]
                self.assertEqual(len(shown), 1)
                self.assertGreaterEqual(float(shown[0]["xMin"]), float(heading["xMin"]) - 1,
                                        "Expanded logical labels belong inside the statement column")

    def test_existential_condition_heading_is_joined_once(self):
        b = _binding(self.seed, 0, r"y \in \mathbb R", "condition-y")
        tree = scope("There exists", [b], group(leaf("a"), leaf("b"), label=""),
                     continuation="such that the following hold")
        tex, trace, _, pdf = self.render(self.make(display=tree), pdf=bool(self.native))
        if self.native:
            text = self.pdf_text(pdf)
            self.assertEqual(text.count("such that the following hold"), 1)
            self.assertEqual(len([w for w in self.pdf_words(pdf) if w["text"] == "•"]), 2)
            self.assertEqual([e["tex"] for e in trace if e["kind"] == "formula" and
                              e["tex"] in {"a", "b"}], ["a", "b"])
        else:
            self.assertEqual(tex.count("such that the following hold"), 1)
            self.assertEqual(tex.count(r"\item "), 2)

    def test_conjunction_conditions_have_separate_rows(self):
        tex, trace, _, pdf = self.render(
            self.make(display=group(leaf("a"), leaf("b"), leaf("c"))), pdf=True)
        self.assertEqual(tex.count(r"\item "), 3)
        self.assertEqual([e["tex"] for e in trace if e["kind"] == "formula"], ["a", "b", "c"])
        if self.native:
            words = self.pdf_words(pdf)
            bullets = sorted((w for w in words if w["text"] == "•"),
                             key=lambda w: float(w["yMin"]))
            atoms = [next(w for w in words if w["text"] == name) for name in ["a", "b", "c"]]
            self.assertEqual(len(bullets), 3)
            self.assertEqual(sorted(atoms, key=lambda w: float(w["yMin"])), atoms)
            for bullet, atom in zip(bullets, atoms):
                self.assertLess(abs(float(bullet["yMax"]) - float(atom["yMax"])), 4,
                                "An atomic condition's bullet belongs on its formula line")
                self.assertLess(float(bullet["xMax"]), float(atom["xMin"]))
            # A numbered item owns its marker column. Nested group and scope
            # labels must follow that marker, not overwrite the same gutter.
            first = r"\mathrm{FIRSTROW}"
            left = _binding(self.seed, 0, r"\mathrm{INNERA}", "enumeration-a")
            right = _binding(self.seed, 1, r"\mathrm{INNERB}", "enumeration-b")
            nested = group(leaf(first), group(
                scope("Choose", [left], leaf("P")),
                scope("Take", [right], leaf("Q")),
                label="Either", role="alternatives"), label="", role="alternatives")
            _, nested_trace, _, nested_pdf = self.render(self.make(display=nested), pdf=True)
            self.assertEqual([e["tex"] for e in nested_trace if e["kind"] == "formula"],
                             [first, left["tex"], "P", right["tex"], "Q"])
            words = self.pdf_words(nested_pdf)

            def unique_word(text):
                matches = [word for word in words if word["text"] == text]
                self.assertEqual(len(matches), 1, f"Expected one visible {text!r}: {words}")
                return matches[0]

            for marker, label, math in [("2.", "Either", None),
                                        ("(a)", "Choose", "INNERA"),
                                        ("(b)", "Take", "INNERB")]:
                marker_word, label_word = unique_word(marker), unique_word(label)
                self.assertLess(float(marker_word["xMax"]), float(label_word["xMin"]),
                                "An enumeration marker and semantic label need separate rectangles")
                self.assertLess(abs(float(marker_word["yMax"]) - float(label_word["yMax"])), 4)
                if math is not None:
                    math_word = unique_word(math)
                    self.assertLess(float(label_word["xMax"]), float(math_word["xMin"]))
                    self.assertLess(abs(float(label_word["yMax"]) - float(math_word["yMax"])), 4)
            for text in ["FIRSTROW", "P", "Q"]:
                unique_word(text)

            # Multi-premise assumptions use the same atomic item form as
            # ordinary conjunctions. A display row would orphan its bullet.
            premise_a = _binding(self.seed, 0, "A", "premise-a")
            premise_b = _binding(self.seed, 1, "B", "premise-b")
            assumption = {"kind": "assumption", "label": "If",
                          "bindings": [premise_a, premise_b],
                          "premises": [leaf("A"), leaf("B")],
                          "continuation": "", "body": leaf("C")}
            _, _, _, assumption_pdf = self.render(self.make(display=assumption), pdf=True)
            words = self.pdf_words(assumption_pdf)
            bullets = sorted((w for w in words if w["text"] == "•"),
                             key=lambda w: float(w["yMin"]))
            atoms = [next(w for w in words if w["text"] == name) for name in ("A", "B")]
            self.assertEqual(len(bullets), len(atoms))
            for bullet, atom in zip(bullets, atoms):
                self.assertLess(abs(float(bullet["yMax"]) - float(atom["yMax"])), 4,
                                "A premise bullet must share its mathematical line")

    def test_compound_siblings_are_separated_without_reordering(self):
        b = _binding(self.seed, 0, r"x \in X", "sibling-x")
        tree = group(leaf("P"), leaf("R"), scope("For every", [b], leaf("Q(x)")), leaf("S"))
        tex, trace, _, _ = self.render(self.make(display=tree))
        self.assertEqual(tex.count(r"\item "), 4)
        # The frozen renderer inserted gaps on both sides of a compound
        # sibling; checking bullets alone silently lost this spacing rule.
        body = tex.split(r'\begin{document}', 1)[1]
        self.assertEqual(body.count(r'\PrintConditionGap'), 2)
        items = list(re.finditer(r"\\item ", body))
        self.assertLess(items[1].start(), body.index(r"\PrintConditionGap"))
        self.assertLess(body.index(r"\PrintConditionGap"), items[2].start())
        leaves = [e["tex"] for e in trace if e["kind"] == "formula" and e["tex"] in {"P","R","Q(x)","S"}]
        self.assertEqual(leaves, ["P", "R", "Q(x)", "S"])

    def test_scope_header_stays_with_its_body(self):
        b = _binding(self.seed, 0, r"x \in X", "header-x")
        tex, _, _, _ = self.render(self.make(display=scope("There exists", [b], leaf("P(x)"))))
        keep = "PrintScopeKeepNext" if self.native else "nobreak"
        self.assertRegex(tex, rf"\\{keep}\s*\\begin\{{PrintScope\}}")
        if self.native:
            # Place the actual production TeX scope at the foot of a fresh
            # page. A nonbreaking command after the header alone can still
            # strand that header above the body on the next page.
            header = r"\PrintLogicRow{There exists}"
            position = tex.index(header)
            guard = max(tex.rfind(marker, max(0, position - 100), position)
                        for marker in (r"\PrintScopeNeedspace", r"\Needspace{4\baselineskip}"))
            scope_start = guard if guard >= 0 else position
            scope_end = tex.index(r"\end{PrintScope}", position) + len(r"\end{PrintScope}")
            preamble = tex[:tex.index(r"\begin{document}")]
            stressed = (preamble + "\\begin{document}\n"
                        "\\vspace*{0.95\\textheight}\n" +
                        tex[scope_start:scope_end] + "\n\\end{document}\n")
            folder = self.folder / "scope-page-boundary"
            folder.mkdir(exist_ok=True)
            source = folder / "scope-page-boundary.tex"
            source.write_text(stressed, encoding="utf-8")
            result = subprocess.run(
                ["lualatex", "-interaction=nonstopmode", "-halt-on-error",
                 f"-output-directory={folder}", str(source)],
                cwd=ROOT, env=os.environ.copy(), capture_output=True, text=True,
                timeout=120, check=False)
            self.assertEqual(result.returncode, 0, result.stdout[-2000:] + result.stderr[-1000:])
            pdf = source.with_suffix(".pdf")
            pdftotext = ROOT / ".local/tex-runtime/usr/bin/pdftotext"
            extractor = str(pdftotext) if pdftotext.is_file() else "pdftotext"
            extracted = subprocess.run([extractor, "-layout", str(pdf), "-"],
                                       capture_output=True, text=True, check=False, timeout=30)
            self.assertEqual(extracted.returncode, 0, extracted.stderr)
            pages = extracted.stdout.split("\f")
            headers = [i for i, page in enumerate(pages) if "There exists" in page]
            bodies = [i for i, page in enumerate(pages)
                      if re.search(r"P\s*\(\s*x\s*\)", page)]
            self.assertEqual(len(headers), 1, pages)
            self.assertEqual(len(bodies), 1, pages)
            self.assertEqual(headers, bodies,
                             "The existential header and first formula split across pages")

    def test_lean_identity_and_data_field_names_are_blue(self):
        tex, _, _, _ = self.render(single_declaration(self.seed, "structure"))
        self.assertIn(r"\PrintIdentity{Lean}{\textcolor{leanname}{\textsf{", tex)
        self.assertIn(r"\PrintFieldCaption{count}", tex)
        self.assertIn(r"\definecolor{leanname}{HTML}{1765A3}", tex)
        self.assertRegex(tex, r"\\newcommand\{\\PrintFieldCaption\}.*\\color\{leanname\}")

    def test_continuation_names_registered_outside_measurement(self):
        plan = self.make(display=group(*(leaf(f"x = {i}") for i in range(90))))
        title = plan["blocks"][0]["value"]["title"]
        tex, _, log, pdf = self.render(plan, pdf=True)
        self.assertEqual(tex.count(r"\label{decl:"), 1)
        self.assertEqual(tex.count(r"\label{decl-end:"), 1)
        self.assertIn(r"\KeepIfFits{", tex)
        preamble, body = tex.split(r"\begin{document}", 1)
        registrations = re.findall(r"\\PrintRegisterDeclaration\{decl:[^}]+\}"
                                   r"\{decl-end:[^}]+\}\{([^}]+)\}", preamble)
        self.assertEqual(registrations, [title])
        self.assertNotIn(r"\PrintRegisterDeclaration", body,
                         "Registration must not run inside a measured declaration")
        # Many declarations must not become one unbounded TeX input line.
        # Use the real multi-declaration seed, not the single-declaration case.
        multi_tex, _, _, _ = self.render(self.seed)
        registration_lines = [line for line in multi_tex.splitlines()
                              if r"\PrintRegisterDeclaration{decl:" in line]
        self.assertEqual(len(registration_lines), len(seed_declarations(self.seed)))
        self.assertTrue(all(line.count(r"\PrintRegisterDeclaration{decl:") == 1
                            for line in registration_lines),
                        "Each host registration must have its own bounded input line")
        if self.native:
            self.assertTrue(pdf.startswith(b"%PDF-"))
            self.assertNotRegex(log.lower(), r"duplicate (?:destination|label)")
            pages = [page for page in self.pdf_text(pdf).split("\f") if page.strip()]
            self.assertGreaterEqual(len(pages), 2)
            self.assertNotIn("(continued)", pages[0])
            self.assertTrue(all(title in page and "(continued)" in page for page in pages[1:]),
                            "Every continuation page needs the declaration title")

    def test_comments_only_change_prose(self):
        a, trace_a, _, _ = self.render(self.make(doc="First explanation."))
        b, trace_b, _, _ = self.render(self.make(doc="Another explanation with # and `code`."))
        self.assertNotEqual(a, b)
        self.assertEqual([e for e in trace_a if e["kind"] == "formula"],
                         [e for e in trace_b if e["kind"] == "formula"])

    def test_literal_ensuremath_in_text_and_math(self):
        tex, _, log, pdf = self.render(self.make(doc=r"Literal \ensuremath{V}; explicit $\ensuremath{\mathcal V}$.",
                                           display=leaf(r"f\in\ensuremath{\mathcal V}")), pdf=True)
        self.assertIn(r"Literal \textbackslash{}ensuremath\{V\}", tex)
        self.assertIn(r"\ensuremath{\mathcal V}", tex)
        if self.native:
            self.assertTrue(pdf.startswith(b"%PDF-"))
            self.assertNotIn("Overfull", log)

    def test_long_logic_rows_wrap_without_shrinking(self):
        b = _binding(self.seed, 0, r"V\text{ a vector space}", "long-V")
        polynomial = " + ".join(rf"a_{{{i}}} x^{{{i}}}" for i in range(18))
        tree = scope("For every", [b], group(leaf(polynomial), leaf("p=p")))
        tex, trace, log, pdf = self.render(self.make(display=tree), pdf=True)
        consumed = [e["tex"] for e in trace if e["kind"] == "formula"]
        self.assertEqual(consumed, [b["tex"], polynomial, "p=p"])
        terms = re.findall(r"a_\{(\d+)\}\s*x\^\{(\d+)\}", consumed[1])
        self.assertEqual(terms, [(str(i), str(i)) for i in range(18)])
        self.assertNotRegex(tex, r"\\(?:resizebox|scalebox|tiny)")
        if self.native:
            self.assertTrue(pdf.startswith(b"%PDF-"))
            self.assertNotIn("Overfull", log)
            # Candidate and expanded branches may both occur in TeX source;
            # the PDF must contain every actual monomial exactly once.
            physical_terms = re.findall(r"a(\d+)\s*x(\d+)", self.pdf_text(pdf))
            self.assertEqual(physical_terms, [(str(i), str(i)) for i in range(18)],
                             "Physical line breaks must preserve every ordered monomial once")
            # This matrix is narrow but taller than a text line. A width-only
            # fit decision would place its top above the introductory label.
            tall = r"\begin{matrix}\text{TOPHEIGHT}\\1\\2\\3\\4\\5\end{matrix}"
            tree = scope("For every", [b], leaf(tall), compact=True)
            _, tall_trace, tall_log, tall_pdf = self.render(self.make(display=tree), pdf=True)
            self.assertEqual([e["tex"] for e in tall_trace if e["kind"] == "formula"],
                             [b["tex"], tall])
            self.assertNotIn("Overfull", tall_log)
            words = self.pdf_words(tall_pdf)
            tops = [float(w["yMin"]) for w in words if w["text"] == "TOPHEIGHT"]
            labels = [float(w["yMin"]) for w in words if w["text"] == "every"]
            self.assertEqual(len(tops), 1)
            self.assertEqual(len(labels), 1)
            self.assertGreater(tops[0], labels[0],
                               "Tall formulas must expand below their scope introduction")
            # Exercise the same tall operand as an atomic condition, where
            # bullet layout must also retain a real expanded display fallback.
            item_tall = tall.replace("TOPHEIGHT", "TOPITEMHEIGHT")
            after = r"\mathrm{AFTERTALL}"
            _, item_trace, item_log, item_pdf = self.render(
                self.make(display=group(leaf(item_tall), leaf(after))), pdf=True)
            self.assertEqual([e["tex"] for e in item_trace if e["kind"] == "formula"],
                             [item_tall, after])
            self.assertNotIn("Overfull", item_log)
            words = self.pdf_words(item_pdf)
            first = [float(w["yMin"]) for w in words if w["text"] == "TOPITEMHEIGHT"]
            second = [float(w["yMin"]) for w in words if w["text"] == "AFTERTALL"]
            self.assertEqual(len(first), 1)
            self.assertEqual(len(second), 1)
            self.assertLess(first[0], second[0])

    def test_long_scope_splits_across_pages(self):
        b = _binding(self.seed, 0, r"x \in \mathbb R", "page-x")
        tree = scope("For every", [b], group(*(leaf(f"x = {i}") for i in range(90))))
        # Exercise nested list/frame depth beyond the old LaTeX list limit,
        # while preserving every original leaf and its order.
        for i in range(8):
            binder = _binding(self.seed, 0, rf"z_{{{i}}} \in \mathbb R", f"page-z-{i}")
            tree = scope("For every", [binder], group(leaf("0=0"), tree))
        tex, trace, log, pdf = self.render(self.make(display=tree), pdf=True)
        leaves = [e["tex"] for e in trace if e["kind"] == "formula" and e["tex"].startswith("x = ")]
        self.assertEqual(leaves, [f"x = {i}" for i in range(90)])
        self.assertEqual(sum(e["kind"] == "scope" for e in trace), 9)
        self.assertIn("x = 89", tex)
        if self.native:
            self.assertTrue(pdf.startswith(b"%PDF-"))
            pages = re.search(r"\((\d+) pages?,", log)
            self.assertIsNotNone(pages, "LuaLaTeX did not report the page count")
            self.assertGreaterEqual(int(pages.group(1)), 2)
            self.assertNotIn("Overfull", log)

    def test_heading_intro_reserves_measured_description_and_body_space(self):
        tex, _, log, pdf = self.render(self.make(doc="A multi-line mathematical description. " * 12), pdf=True)
        self.assertIn(r"\Needspace{6\baselineskip}", tex)
        self.assertIn(r"\PrintComment{", tex)
        self.assertLess(tex.index(r"\PrintHeading{01}"), tex.index(r"\PrintComment{"))
        if self.native:
            self.assertTrue(pdf.startswith(b"%PDF-"))
            self.assertNotIn("Overfull", log)
            plan = self.make(doc="Section's first declaration has a measured description. " * 12)
            title = plan["blocks"][0]["value"]["title"]
            section = deepcopy(self.seed["blocks"][0])
            section["title"] = "Boundary section marker"
            section["children"] = plan["blocks"]
            plan["blocks"] = [section]
            section_tex, _, _, _ = self.render(plan, pdf=True)
            stressed = section_tex.replace(
                r"\begin{document}",
                "\\begin{document}\n\\vspace*{0.78\\textheight}", 1)
            folder = self.folder / "section-page-boundary"
            folder.mkdir(exist_ok=True)
            source = folder / "section-page-boundary.tex"
            source.write_text(stressed, encoding="utf-8")
            result = subprocess.run(
                ["lualatex", "-interaction=nonstopmode", "-halt-on-error",
                 f"-output-directory={folder}", str(source)],
                cwd=ROOT, env=os.environ.copy(), capture_output=True, text=True,
                timeout=120, check=False)
            self.assertEqual(result.returncode, 0,
                             result.stdout[-2000:] + result.stderr[-1000:])
            pdftotext = ROOT / ".local/tex-runtime/usr/bin/pdftotext"
            extractor = str(pdftotext) if pdftotext.is_file() else "pdftotext"
            extracted = subprocess.run(
                [extractor, "-layout", str(source.with_suffix(".pdf")), "-"],
                capture_output=True, text=True, check=False, timeout=30)
            self.assertEqual(extracted.returncode, 0, extracted.stderr)
            pages = extracted.stdout.split("\f")
            section_pages = [i for i, page in enumerate(pages)
                             if "Boundary section marker" in page]
            title_pages = [i for i, page in enumerate(pages) if title in page]
            self.assertEqual(len(section_pages), 1, pages)
            self.assertEqual(len(title_pages), 1, pages)
            self.assertEqual(section_pages, title_pages,
                             "Section heading and first declaration title split across pages")

    def test_description_precedes_identity_and_context(self):
        tex, _, _, _ = self.render(self.make(doc="Description precedes identity."))
        self.assertLess(tex.index(r"\PrintComment{Description"), tex.index(r"\PrintIdentity{Lean}"))
        self.assertLess(tex.index(r"\PrintIdentity{Lean}"), tex.index(r"\begin{PrintStatement}"))
        if self.native:
            plan = self.make()
            declaration = plan["blocks"][0]["value"]
            binding = _binding(self.seed, 0, r"\mathrm{CONTEXTVALUE}", "context-value")
            declaration["context"] = [binding]
            declaration["contextRows"] = [{"label": "Parameters", "bindings": [binding]}]
            declaration["logicalEvidence"]["context"] = [binding["originalBinding"]]
            declaration = canonical_rekey(declaration, declaration["occurrenceKey"], plan["contractVersion"])
            replace_single_declaration(plan, declaration)
            _, _, _, pdf = self.render(plan, pdf=True)
            words = self.pdf_words(pdf)
            labels = [w for w in words if w["text"] == "Parameters"]
            values = [w for w in words if w["text"] == "CONTEXTVALUE"]
            self.assertEqual(len(labels), 1)
            self.assertEqual(len(values), 1)
            self.assertLess(abs(float(labels[0]["yMax"]) - float(values[0]["yMax"])), 4,
                            "Context labels must align with their first content row")
            self.assertLess(float(labels[0]["xMax"]), float(values[0]["xMin"]))
            heading_word = declaration["title"].split()[0]
            headings = [w for w in words if w["text"] == heading_word]
            self.assertEqual(len(headings), 1)
            body_left = float(headings[0]["xMin"])
            self.assertLess(float(labels[0]["xMax"]), body_left,
                            "Parameters belongs in the gutter, outside the body column")
            self.assertAlmostEqual(float(values[0]["xMin"]), body_left, delta=1,
                                   msg="The context value must start in the normal body column")
            # Selected v3 editorial labels are independent of the source's
            # result sort. Exercise a definition introduction followed by each
            # kind of labelled first body row, without rewriting Lean evidence.
            binder = _binding(self.seed, 0, r"x : \mathbb N", "intro-x")
            cases = [
                ("Let", {"kind": "let", "label": "Let", "bindings": [binder],
                         "body": leaf("P")}, [binder["tex"], "P"], True),
                ("There", scope("There exists", [binder], leaf("P")), [binder["tex"], "P"], True),
                ("All", group(leaf("P"), leaf("Q")), ["P", "Q"], True),
                ("P", group(leaf("P"), leaf("Q"), label=""), ["P", "Q"], False),
            ]
            for own_label, tree, formulas, outer_in_gutter in cases:
                with self.subTest(first_row=own_label):
                    definition = self.make(kind="definition", display=tree)
                    declaration = definition["blocks"][0]["value"]
                    declaration["introduction"] = {"signature": None, "lead": None, "label": "means:"}
                    replace_single_declaration(definition, canonical_rekey(
                        declaration, declaration["occurrenceKey"], definition["contractVersion"]))
                    _, trace, _, pdf = self.render(definition, pdf=True)
                    self.assertEqual([e["tex"] for e in trace if e["kind"] == "formula"], formulas)
                    words = self.pdf_words(pdf)
                    outer = [w for w in words if w["text"] == "means:"]
                    inner = [w for w in words if w["text"] == own_label]
                    self.assertEqual(len(outer), 1)
                    self.assertEqual(len(inner), 1)
                    self.assertLess(float(outer[0]["xMax"]), float(inner[0]["xMin"]),
                                    "The introduction and first row label must occupy separate space")
                    heading_word = declaration["title"].split()[0]
                    headings = [w for w in words if w["text"] == heading_word]
                    self.assertEqual(len(headings), 1)
                    body_left = float(headings[0]["xMin"])
                    if outer_in_gutter:
                        self.assertLess(float(outer[0]["xMax"]), body_left)
                    else:
                        # An unlabelled group's first atomic item must consume
                        # the pending caption once; its marker owns the gutter.
                        self.assertGreaterEqual(float(outer[0]["xMin"]), body_left - 1)
                        markers = sorted((w for w in words if w["text"] == "•"),
                                         key=lambda w: float(w["yMin"]))
                        self.assertEqual(len(markers), 2)
                        self.assertLess(float(markers[0]["xMax"]), float(outer[0]["xMin"]))
                        self.assertEqual(sum(w["text"] == "Q" for w in words), 1)
                    self.assertGreaterEqual(float(inner[0]["xMin"]), body_left - 1,
                                            "Only the first row label moves into the body")

    def test_documented_proposition_fields_use_lean_names(self):
        self.assertGreaterEqual(self.seed["contractVersion"], 3,
                                "Refresh HeldOut.lean to test the current shared editorial policy")
        p = single_declaration(self.seed, "structure")
        d = p["blocks"][0]["value"]
        field = d["fields"][0]
        field["name"] = "positive_definite"
        field["doc"] = "A repetitive description."
        field["isProp"] = True
        if p["contractVersion"] >= 3:
            field["presentation"] = {"caption": field["name"], "description": ""}
        field["evidence"]["name"] = field["name"]
        field["evidence"]["doc"] = field["doc"]
        field["evidence"]["isProp"] = True
        d["logicalEvidence"]["fields"][0]["name"] = field["name"]
        d["logicalEvidence"]["fields"][0]["doc"] = field["doc"]
        d["logicalEvidence"]["fields"][0]["isProp"] = True
        d = canonical_rekey(d, d["occurrenceKey"], p["contractVersion"])
        replace_single_declaration(p, d)
        tex, trace, _, pdf = self.render(p, pdf=True)
        self.assertIn(r"\PrintFieldCaption{positive\_\allowbreak{}definite}", tex)
        self.assertNotIn("A repetitive description.", tex,
                         "The frozen renderer deliberately suppressed redundant field prose")
        self.assertIn(r"\PrintMeasured{", tex)
        if self.native:
            text = self.pdf_text(pdf)
            self.assertRegex(text, r"positive_definite[^\n]*count\s*∈\s*N\b")
            self.assertEqual(text.count("positive_definite"), 1)
            self.assertNotIn("A repetitive description.", text)
            # Same field identity and formulas, a deliberately long caption.
            # Physical fallback must not change the semantic consumption trace.
            long_plan = deepcopy(p)
            long_decl = long_plan["blocks"][0]["value"]
            name = "A long descriptive field caption that occupies the whole available line " * 2 + "CAPTIONEND"
            long_decl["fields"][0]["name"] = name
            if long_plan["contractVersion"] >= 3:
                long_decl["fields"][0]["presentation"]["caption"] = name
            long_decl["fields"][0]["evidence"]["name"] = name
            long_decl["logicalEvidence"]["fields"][0]["name"] = name
            _, long_trace, log, long_pdf = self.render(long_plan, pdf=True)
            self.assertEqual(trace, long_trace)
            self.assertNotIn("Overfull", log)
            lines = self.pdf_text(long_pdf).splitlines()
            captions = [i for i, line in enumerate(lines) if "CAPTIONEND" in line]
            formulas = [i for i, line in enumerate(lines) if re.search(r"\bcount\s*∈\s*N\b", line)]
            self.assertTrue(captions, lines)
            self.assertEqual(len(formulas), 1, lines)
            self.assertGreater(formulas[0], max(captions),
                               "A long field caption must expand above its formula")

    def test_literal_field_names_use_regular_sans_serif(self):
        tex, _, _, _ = self.render(single_declaration(self.seed, "structure"))
        self.assertIn(r"\PrintFieldCaption{count}", tex)
        self.assertRegex(tex, r"\\newcommand\{\\PrintFieldCaption\}.*\\mdseries\\sffamily")

    def test_default_layout_matches_scoped(self):
        p = self.make(display=scope("For every", [_binding(self.seed, 0, "x : X", "layout-x")], leaf("x=x")))
        tex, trace, _, _ = self.render(p)
        self.assertIn(r"\begin{PrintScope}", tex)
        self.assertEqual([e["label"] for e in trace if e["kind"] == "scope"], ["For every"])
        self.assertIn(r"\PrintLogicRow{For every}", tex)

    def test_scoped_layout_keeps_logic_in_body(self):
        p = self.make(display=scope("For every", [_binding(self.seed, 0, "x : X", "body-x")], leaf("x=x")))
        tex, _, _, _ = self.render(p)
        self.assertLess(tex.index(r"\begin{PrintStatement}"), tex.index(r"\PrintLogicRow{For every}"))
        self.assertLess(tex.index(r"\PrintLogicRow{For every}"), tex.index(r"\end{PrintStatement}"))
        self.assertIn(r"\normalfont\normalsize", tex)

    def test_deterministic_document(self):
        p = self.make(doc="Identical source yields identical typography.")
        first, events, _, _ = self.render(p)
        self.cache.clear()
        second, later, _, _ = self.render(p)
        self.assertEqual(first, second)
        self.assertEqual(events, later)


if __name__ == "__main__":
    unittest.main()
