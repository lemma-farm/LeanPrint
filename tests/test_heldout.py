"""A21: independently specified Lean source → plan → TeX/HTML checks.

Build `tests/HeldOut.lean` and `tests/HeldOutImported.lean` first, then run this file. The
fixture imports no Mathlib or project-specific mathematical profile. This test
does not generate its own expected plan from the implementation.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PLAN = ROOT / "output/acceptance/heldout-plan.json"
REFERENCE = ROOT / "output/acceptance/heldout-reference-plan.json"
IMPORTED = ROOT / "output/acceptance/heldout-imported-plan.json"
sys.path.insert(0, str(ROOT / "python"))
from leanprint.render_tex import declarations_of, render_tex_with_trace  # noqa: E402

ORDER = [
    "HeldOut.IndexedChoice",
    "HeldOut.sum_comm",
    "HeldOut.index_lt",
    "HeldOut.sum_comm",
    "HeldOut.unfamiliarLabel",
]
TITLES = [
    "Dependent finite choice",
    "First count symmetry",
    "Index bound",
    "Second count symmetry",
    "Unfamiliar literal",
]


def require(condition: bool, explanation: str) -> None:
    if not condition:
        raise AssertionError(explanation)


def walk(node):
    if isinstance(node, dict):
        yield node
        for value in node.values():
            yield from walk(value)
    elif isinstance(node, list):
        for value in node:
            yield from walk(value)


def span_check(span: dict) -> None:
    source = Path(span["file"])
    if not source.is_absolute():
        source = ROOT / source
    require(source.is_file(), f"missing source file {source}")
    actual = source.read_bytes()[span["startByte"]:span["endByte"]].decode("utf-8")
    require(actual == span["text"], f"source bytes differ for {source}: {span['startByte']}:{span['endByte']}")


def find_fallback(node: dict) -> str | None:
    for item in walk(node):
        fallback = item.get("leanFallback")
        if isinstance(fallback, str) and "x_<&>" in fallback:
            return fallback
    return None


def check_plan(plan: dict, reference: dict) -> None:
    require(plan["schema"] == reference["schema"] == 3, "both exports must use schema 3")
    declarations = declarations_of(plan)
    require([d["id"] for d in declarations] == ORDER, "selected identities or order changed")
    require([d["title"] for d in declarations] == TITLES, "document titles or order changed")
    require(len(set(d["occurrenceKey"] for d in declarations)) == 5,
            "repeated theorem selections share an occurrence key")
    require(declarations[1]["id"] == declarations[3]["id"] and
            declarations[1]["occurrenceKey"] != declarations[3]["occurrenceKey"],
            "declaration and occurrence identity were conflated")

    sections = [b for b in plan["blocks"] if b["kind"] == "section"]
    require([s["title"] for s in sections] == ["Finite data", "Repeated selection and fallback"],
            "section transitions changed")
    require([len(s["children"]) for s in sections] == [3, 2], "section membership changed")

    record = declarations[0]["logicalEvidence"]
    fields = record["fields"]
    require([f["name"] for f in fields] == ["count", "pick", "assign"],
            "dependent structure fields changed")
    count_id = fields[0]["binderId"]
    require(isinstance(count_id, str) and count_id, "first field lost its binder identity")
    require(any(count_id in item.get("references", []) for item in walk(fields[1]["type"])),
            "Fin (count + 1) lost its dependency on the prior field")
    require(fields[0]["id"] != count_id, "field projection and local binder identity collapsed")

    fallback = find_fallback(declarations[-1]["displayBody"])
    require(fallback is not None, "unfamiliar string literal lacks generated Lean fallback")
    require("\\LeanCode" not in fallback, "generated Lean fallback contains presentation TeX")

    coverage = plan["coverage"]
    require(coverage["version"] == 1 and coverage["selectionKnown"] and
            coverage["accountingComplete"], "pretty selection accounting is incomplete")
    require([s["declarationId"] for s in coverage["selected"]] == ORDER,
            "coverage selected list differs from source selection order")
    require(coverage["counts"] == {
        "selected": 5, "rendered": 4, "fallback": 1,
        "unavailable": 0, "omitted": 0,
    }, "fallback was not classified in coverage")
    fallback_entry = coverage["fallback"][0]
    require(fallback_entry["declarationId"] == "HeldOut.unfamiliarLabel" and
            fallback_entry["occurrenceKey"] == declarations[-1]["occurrenceKey"],
            "fallback coverage does not identify its occurrence")
    require(any(d["code"] == "presentation.fallback" and
                d["occurrenceKey"] == fallback_entry["occurrenceKey"]
                for d in plan["diagnostics"]["entries"]),
            "unknown vocabulary lacks an occurrence-linked diagnostic")
    reference_coverage = reference["coverage"]
    require(reference_coverage["accountingComplete"] and
            reference_coverage["counts"]["selected"] == 4 and
            reference_coverage["counts"]["rendered"] == 4,
            "literal reference coverage is incomplete")

    for d in declarations:
        span = d.get("source")
        require(isinstance(span, dict), f"selected {d['id']} lost exact source")
        span_check(span)
        metadata = d["sourceMetadata"]
        require(metadata["availability"] == "available" and metadata["reason"] is None,
                f"{d['id']} source availability differs from its actual span")
        require(metadata["owner"]["declaration"] == d["id"] and
                metadata["owner"]["moduleName"] == "tests.HeldOut",
                f"{d['id']} lost its original owner")
    literal = {d["id"]: d for d in declarations_of(reference)}
    require(set(ORDER).issubset(literal), "literal reference omits held-out declarations")
    for identity in set(ORDER):
        d = literal[identity]
        require(d["kind"] == "literal", f"{identity} is not a literal reference entry")
        span_check(d["source"])
    require("structure IndexedChoice" in literal["HeldOut.IndexedChoice"]["source"]["text"],
            "record source was replaced by generated Lean")
    require("Nat.add_comm a b" in literal["HeldOut.sum_comm"]["source"]["text"],
            "proof body is missing from literal source")


def katex_environment() -> dict[str, str]:
    env = os.environ.copy()
    if "KATEX_MODULE" not in env:
        candidate = Path("/home/jaume/Projects/Research/ChatGPT/LiveVerso/node_modules/katex/dist/katex.js")
        if candidate.is_file():
            env["KATEX_MODULE"] = str(candidate)
            env.setdefault("KATEX_CSS", str(candidate.with_name("katex.min.css")))
    return env


def check_renderers(plan: dict) -> None:
    tex, tex_trace = render_tex_with_trace(plan)
    require("\\texttt{" in tex and r"\_" in tex and r"\&" in tex,
            "TeX generated-Lean fallback is not visibly escaped")
    labels = re.findall(r"\\label\{decl:([^}]+)\}", tex)
    require(len(labels) == 5 and len(set(labels)) == 5, "TeX declaration targets collide")
    require([e["id"] for e in tex_trace if e["kind"] == "declaration"] == ORDER,
            "TeX traversal differs from selected source order")

    with tempfile.TemporaryDirectory(prefix="leanprint-heldout-") as scratch:
        directory = Path(scratch)
        html_path = directory / "heldout.html"
        trace_path = directory / "html-trace.json"
        run = subprocess.run(
            ["node", str(ROOT / "web/render-cli.ts"), str(PLAN), str(html_path), str(trace_path)],
            cwd=ROOT, env=katex_environment(), text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        require(run.returncode == 0, f"HTML renderer failed: {run.stdout}")
        html = html_path.read_text()
        html_trace = json.loads(trace_path.read_text())
        require(html_trace == tex_trace, "HTML and TeX consumed different plan nodes")
        targets = re.findall(r'<section class="leanprint-declaration" id="([^"]+)"', html)
        require(len(targets) == 5 and len(set(targets)) == 5, "HTML declaration targets collide")
        require("x_&lt;&amp;&gt;" in html and "lean-fallback" in html,
                "HTML did not display escaped generated Lean fallback")
        require("Nat.add_comm a b" in html, "HTML omitted literal source proof body")
        require("Dependent finite choice" in html and "Second count symmetry" in html,
                "HTML omitted held-out selection titles")


def check_imported(plan: dict) -> None:
    require(plan["schema"] == 3 and len(declarations_of(plan)) == 1,
            "imported selection did not produce one schema-3 declaration")
    declaration = declarations_of(plan)[0]
    require(declaration["id"] == "Nat.add_comm", "imported theorem identity changed")
    require(declaration["source"] is None,
            "imported theorem was assigned a fabricated local source span")
    metadata = declaration["sourceMetadata"]
    owner = metadata["owner"]
    require(isinstance(owner, dict) and owner["declaration"] == "Nat.add_comm" and
            isinstance(owner["moduleName"], str) and owner["moduleName"] and
            owner["moduleName"] != "tests.HeldOutImported",
            "imported theorem lost its actual module ownership")
    require(metadata["availability"] in {"unknown", "unavailable"} and
            isinstance(metadata["reason"], str) and metadata["reason"],
            "missing imported source has no explicit absence reason")
    coverage = plan["coverage"]
    require(coverage["selectionKnown"] and coverage["accountingComplete"] and
            coverage["counts"]["selected"] == 1 and
            coverage["counts"]["rendered"] + coverage["counts"]["fallback"] == 1,
            "imported theorem is absent from complete coverage")


def main() -> None:
    require(PLAN.is_file() and REFERENCE.is_file() and IMPORTED.is_file(),
            "build both held-out Lean fixtures to generate source-derived plans")
    plan = json.loads(PLAN.read_text())
    reference = json.loads(REFERENCE.read_text())
    imported = json.loads(IMPORTED.read_text())
    check_plan(plan, reference)
    check_renderers(plan)
    check_imported(imported)
    print("A21 held-out local/imported Lean source, plans, TeX and HTML verified")


if __name__ == "__main__":
    main()
