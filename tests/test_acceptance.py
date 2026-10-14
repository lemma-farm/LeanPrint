"""Independent corpus expectations and checks for generated target artifacts.

The eight expected files were captured from source projects before the new
renderers. Never rewrite them from a LeanPrint output. `scripts/validate.py`
calls `check_generated` in full mode; missing products are reported as blocked.
"""
from __future__ import annotations

from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from typing import Any


ROOT = Path(__file__).resolve().parents[1]
CORPUS = ROOT / "tests/corpus"
MANIFEST = CORPUS / "manifest.json"
EXPECTED = CORPUS / "expected"
TARGETS = (
    "ckn-expressions", "ckn-reference", "ckn-targets", "heat-targets",
    "kdv-targets", "coarse-de-giorgi", "coarse-de-giorgi-mathlib", "navier-stokes",
)
SHA256 = re.compile(r"^[0-9a-f]{64}$")


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def read_json(path: Path) -> Any:
    return json.loads(path.read_text(encoding="utf-8"))


def manifest_rows() -> list[dict]:
    manifest = read_json(MANIFEST)
    return [row for group in ("sourceFiles", "testFiles", "outputArtifacts",
                              "licenseFiles", "semanticSnapshots") for row in manifest[group]]


def snapshot(target: str) -> dict:
    return read_json(EXPECTED / f"{target}.presentation.json")


def source_map() -> dict[str, Path]:
    result: dict[str, Path] = {}
    for row in read_json(MANIFEST)["sourceFiles"]:
        copied = ROOT / row["corpusPath"]
        for key in ("source", "relativeSource"):
            if key in row:
                result[row[key]] = copied
    return result


class CorpusTests(unittest.TestCase):
    def test_pinned_manifest_has_the_full_target_set(self) -> None:
        manifest = read_json(MANIFEST)
        self.assertEqual(manifest["schema"], 1)
        self.assertEqual(set(manifest["expectations"]), {f"{name}.json" for name in TARGETS})
        self.assertEqual({Path(row["expectedPath"]).stem.replace(".presentation", "")
                          for row in manifest["semanticSnapshots"]}, set(TARGETS))
        self.assertGreaterEqual(len(manifest["sourceFiles"]), 130)
        self.assertGreaterEqual(len(manifest["testFiles"]), 60)
        rows = manifest["testFiles"]
        def selected(repository: str, suffix: str) -> list[dict]:
            return [row for row in rows if row["repository"] == repository and
                    row["relativeSource"].endswith(suffix)]
        self.assertEqual(len(selected("analysisdefs", ".lean")), 35)
        self.assertEqual(len(selected("analysisdefs", ".py")), 8)
        self.assertEqual(sum(row.get("assertionCount", 0) for row in
                             selected("analysisdefs", ".py")), 78)
        self.assertEqual(sum(row.get("assertionCount", 0) for row in
                             selected("analysisdefs", ".lean")), 250)
        self.assertEqual(len(selected("liveverso", ".ts")), 21)
        self.assertEqual(sum(row.get("assertionCount", 0) for row in
                             selected("liveverso", ".ts")), 65)

    def test_copied_fixture_bytes_and_licenses(self) -> None:
        missing: list[str] = []
        corrupt: list[str] = []
        checked: set[str] = set()
        for row in manifest_rows():
            rel = row.get("corpusPath") or row.get("goldenPath") or row.get("expectedPath")
            if not rel or rel in checked:
                continue
            checked.add(rel)
            path = ROOT / rel
            if not path.is_file():
                missing.append(rel)
                continue
            data = path.read_bytes()
            if len(data) != row["bytes"] or digest(data) != row["sha256"]:
                corrupt.append(rel)
        self.assertEqual(missing, [], "Missing pinned fixture files")
        self.assertEqual(corrupt, [], "Fixture bytes differ from captured manifest")
        self.assertGreaterEqual(len(checked), 175)

    def test_semantic_snapshots_are_independent_and_consistent(self) -> None:
        manifest = read_json(MANIFEST)
        for target in TARGETS:
            with self.subTest(target=target):
                expected = snapshot(target)
                counts = manifest["expectations"][f"{target}.json"]
                self.assertEqual(expected["schema"], 1)
                self.assertEqual(expected["declarations"], counts["declarations"])
                self.assertEqual(expected["structureFields"], counts["structureFields"])
                self.assertEqual(expected["proofPlaceholders"], counts.get("proofPlaceholders", 0))
                self.assertEqual(len(expected["entries"]), counts["declarations"])
                self.assertEqual(sum(len(e["fields"]) for e in expected["entries"]),
                                 counts["structureFields"])
                self.assertEqual(sum(bool(e["hasSorry"]) for e in expected["entries"]),
                                 counts.get("proofPlaceholders", 0))
                names = [e["name"] for e in expected["entries"]]
                # Anonymous notation entries and repeated imported selections
                # are intentional. Order and multiplicity are both significant.
                self.assertTrue(all(isinstance(name, str) and name for name in names))
                self.assertTrue(all(e["leanType"] is not None for e in expected["entries"]))


def issue(gate: str, status: str, detail: str, target: str | None = None) -> dict:
    result = {"gate": gate, "status": status, "detail": detail}
    if target is not None:
        result["target"] = target
    return result


def _all_spans(node: Any, path: str = "$") -> list[tuple[str, dict]]:
    found: list[tuple[str, dict]] = []
    if isinstance(node, dict):
        if {"file", "startByte", "endByte", "text"} <= node.keys():
            found.append((path, node))
        for key, value in node.items():
            found.extend(_all_spans(value, f"{path}.{key}"))
    elif isinstance(node, list):
        for index, value in enumerate(node):
            found.extend(_all_spans(value, f"{path}[{index}]"))
    return found


def _source_integrity(plan: dict, target: str) -> dict:
    spans = _all_spans(plan)
    if not spans:
        return issue("source-provenance", "fail", "No exact source spans in exported plan", target)
    sources = source_map()
    unresolved: list[str] = []
    invalid: list[str] = []
    for location, span in spans:
        source = sources.get(span["file"], Path(span["file"]))
        if not source.is_file():
            unresolved.append(f"{location}: {span['file']}")
            continue
        data = source.read_bytes()
        start, end = span["startByte"], span["endByte"]
        if not isinstance(start, int) or not isinstance(end, int) or start < 0 or end < start:
            invalid.append(f"{location}: invalid byte range")
            continue
        try:
            actual = data[start:end].decode("utf-8")
        except UnicodeDecodeError:
            invalid.append(f"{location}: range splits a UTF-8 character")
            continue
        if actual != span["text"]:
            invalid.append(f"{location}: source text differs at byte range {start}:{end}")
    if invalid:
        return issue("source-provenance", "fail", "; ".join(invalid[:8]), target)
    if unresolved:
        return issue("source-provenance", "blocked", "; ".join(unresolved[:8]), target)
    return issue("source-provenance", "pass", f"Verified {len(spans)} exact UTF-8 source spans", target)


def _field_names(decl: dict) -> list[str]:
    original = decl.get("logicalEvidence") or {}
    fields = original.get("fields", []) if isinstance(original, dict) else []
    if not fields:
        fields = [field.get("evidence", field) for field in decl.get("fields", [])]
    return [field.get("name", "") for field in fields]


def _compare_plan(plan: dict, target: str) -> list[dict]:
    expected = snapshot(target)
    results: list[dict] = []
    if plan.get("schema") != 3:
        return [issue("plan-schema", "fail", f"Expected schema 3, got {plan.get('schema')!r}", target)]
    if plan.get("contractVersion") != 1:
        return [issue("plan-contract", "fail",
                      f"Expected contractVersion 1, got {plan.get('contractVersion')!r}", target)]
    actual = plan.get("declarations")
    if not isinstance(actual, list):
        return [issue("plan-parity", "fail", "No declarations array", target)]
    def block_ids(blocks: list) -> list[str]:
        names = []
        for block in blocks:
            if not isinstance(block, dict):
                continue
            if block.get("kind") == "declaration":
                value = block.get("value", {})
                names.append(value.get("id", value.get("name", "")))
            names.extend(block_ids(block.get("children", [])))
        return names
    blocks = plan.get("blocks")
    if not isinstance(blocks, list):
        results.append(issue("document-inventory", "fail", "No ordered blocks array", target))
    else:
        listed = [entry.get("id", entry.get("name")) for entry in actual]
        walked = block_ids(blocks)
        results.append(issue("document-inventory", "pass" if listed == walked else "fail",
                             f"All {len(listed)} declarations appear once in document order" if listed == walked
                             else f"Block traversal has {len(walked)} declarations vs {len(listed)} index entries", target))
    old = expected["entries"]
    actual_names = [entry.get("id", entry.get("name")) for entry in actual]
    old_names = [entry["name"] for entry in old]
    if actual_names == old_names:
        results.append(issue("declaration-order", "pass", f"All {len(old)} names agree", target))
    else:
        first = next((i for i, pair in enumerate(zip(actual_names, old_names)) if pair[0] != pair[1]),
                     min(len(actual_names), len(old_names)))
        results.append(issue("declaration-order", "fail",
                             f"Expected {len(old_names)}, got {len(actual_names)}; first mismatch at {first}: "
                             f"{actual_names[first:first+1]} vs {old_names[first:first+1]}", target))
    mismatches = []
    for i, (new, prior) in enumerate(zip(actual, old)):
        original_kind = prior["kind"]
        planned_kind = new.get("kind")
        if original_kind in {"notation", "abbrev", "instance"}:
            original = new.get("logicalEvidence") or {}
            evidence_kind = (original.get("evidence") or {}).get("kind") if isinstance(original, dict) else None
            if planned_kind != "literal" or new.get("sourceKind", evidence_kind) != original_kind:
                mismatches.append(f"{i}:{prior['name']} lost legacy kind {original_kind}")
        elif planned_kind != original_kind:
            mismatches.append(f"{i}:{prior['name']} kind {planned_kind!r} != {original_kind!r}")
        for key in ("leanType", "hasSorry"):
            if new.get(key) != prior.get(key):
                mismatches.append(f"{i}:{prior['name']} {key} {new.get(key)!r} != {prior.get(key)!r}")
        if Counter(_field_names(new)) != Counter(f["name"] for f in prior["fields"]):
            mismatches.append(f"{i}:{prior['name']} original field inventory differs")
    results.append(issue("source-semantics", "fail" if mismatches else "pass",
                         "; ".join(mismatches[:8]) if mismatches else
                         "Kinds, exact Lean types, proof markers, and original fields agree", target))
    results.append(_source_integrity(plan, target))
    return results


def _trace_events(value: Any) -> list[dict] | None:
    if isinstance(value, list) and all(isinstance(e, dict) for e in value):
        return value
    if isinstance(value, dict) and isinstance(value.get("trace"), list):
        return value["trace"]
    return None


def _compare_traces(folder: Path, target: str, declaration_count: int) -> dict:
    paths = [folder / "document.tex.trace.json", folder / "document.html.trace.json"]
    absent = [p.name for p in paths if not p.is_file()]
    if absent:
        return issue("renderer-trace", "blocked", f"Missing independent consumer traces: {', '.join(absent)}", target)
    try:
        left, right = (_trace_events(read_json(path)) for path in paths)
    except (json.JSONDecodeError, UnicodeDecodeError) as exc:
        return issue("renderer-trace", "fail", f"Malformed trace: {exc}", target)
    if left is None or right is None:
        return issue("renderer-trace", "fail", "Trace must be an array of traversal events", target)
    if left != right:
        mismatch = next((i for i, pair in enumerate(zip(left, right)) if pair[0] != pair[1]),
                        min(len(left), len(right)))
        return issue("renderer-trace", "fail",
                     f"TeX and HTML diverge at event {mismatch}; lengths {len(left)} and {len(right)}", target)
    decls = [event for event in left if event.get("kind") == "declaration"]
    if len(decls) != declaration_count:
        return issue("renderer-trace", "fail", f"Trace has {len(decls)} of {declaration_count} declarations", target)
    return issue("renderer-trace", "pass", f"Both consumers agree on {len(left)} ordered events", target)


def _compare_legacy(path: Path, target: str) -> dict:
    """Compare the migrated export to frozen, independently captured visible data."""
    try:
        data = read_json(path)
    except (json.JSONDecodeError, UnicodeDecodeError) as exc:
        return issue("legacy-presentation-parity", "fail", f"Invalid legacy JSON: {exc}", target)
    declarations = data.get("declarations")
    if not isinstance(declarations, list):
        return issue("legacy-presentation-parity", "fail", "Missing declarations array", target)
    expected = snapshot(target)["entries"]
    keys = ("name", "nameTex", "title", "section", "kind", "isProp", "hasSorry",
            "doc", "leanType", "lhs", "type", "definition", "fields", "parameters",
            "parents", "logicalPresentation", "htmlMacros", "newPage")
    mismatches = []
    def tex_of(value: Any) -> str | None:
        return value.get("tex") if isinstance(value, dict) else None
    if len(declarations) != len(expected):
        mismatches.append(f"count {len(declarations)} != {len(expected)}")
    for index, (new, old) in enumerate(zip(declarations, expected)):
        fields = new.get("fields", [])
        shown = [{"name": f.get("name"), "nameTex": f.get("nameTex"),
                  "bindingTex": f.get("bindingTex"), "typeTex": tex_of(f.get("type"))}
                 for f in fields]
        visible = {key: new[key] for key in keys if key in new}
        visible_hash = digest(json.dumps(visible, ensure_ascii=False, sort_keys=True,
                                         separators=(",", ":")).encode())
        comparisons = {
            "name": new.get("name"), "kind": new.get("kind"),
            "leanType": new.get("leanType"), "hasSorry": bool(new.get("hasSorry")),
            "typeTex": tex_of(new.get("type")),
            "definitionTex": tex_of(new.get("definition")),
            "fields": shown, "visiblePresentationSha256": visible_hash,
        }
        for key, value in comparisons.items():
            if value != old.get(key):
                mismatches.append(f"{index}:{old['name']} {key}")
        if "logicalPresentation" in new:
            logical_hash = digest(json.dumps(new["logicalPresentation"], ensure_ascii=False,
                                             sort_keys=True, separators=(",", ":")).encode())
            if logical_hash != old.get("logicalPresentationSha256"):
                mismatches.append(f"{index}:{old['name']} logicalPresentationSha256")
    return issue("legacy-presentation-parity", "fail" if mismatches else "pass",
                 "; ".join(mismatches[:16]) if mismatches else
                 f"All {len(expected)} frozen visible presentations agree", target)


def _scope_labels(logical: Any) -> list[str]:
    labels: list[str] = []
    while isinstance(logical, dict) and logical.get("kind") == "scope":
        label = logical.get("label")
        labels.append("Assume that" if label == "If" else label)
        logical = logical.get("body")
    return labels


def _compare_scope_translation(legacy: dict, plan: dict, target: str) -> tuple[dict | None, int]:
    """Check an actual legacy logical tree reaches the consumed plan in order."""
    old = legacy.get("declarations", [])
    new = plan.get("declarations", [])
    checked = 0
    errors = []
    for index, (before, after) in enumerate(zip(old, new)):
        if before.get("kind") != "theorem":
            continue
        old_type = before.get("type") or {}
        if not isinstance(old_type, dict):
            continue
        labels = _scope_labels(old_type.get("logical"))
        if len(labels) < 2:
            continue
        checked += 1
        consumed = _scope_labels(after.get("displayBody"))
        if consumed[:len(labels)] != labels:
            errors.append(f"{index}:{before.get('name')} {labels!r} became {consumed!r}")
    if not checked:
        return None, 0
    return issue("nested-scope-parity", "fail" if errors else "pass",
                 "; ".join(errors[:8]) if errors else
                 f"Preserved {checked} real nested theorem scope prefixes", target), checked


def check_generated(output_root: Path) -> list[dict]:
    results: list[dict] = []
    nested_scope_count = 0
    for target in TARGETS:
        folder = output_root / target
        plan_path = folder / "plan.json"
        if not plan_path.is_file():
            results.append(issue("plan-export", "blocked", f"Missing {plan_path}", target))
            continue
        try:
            plan = read_json(plan_path)
        except (json.JSONDecodeError, UnicodeDecodeError) as exc:
            results.append(issue("plan-export", "fail", f"Invalid JSON: {exc}", target))
            continue
        try:
            results.extend(_compare_plan(plan, target))
        except (KeyError, TypeError, ValueError, AttributeError, IndexError) as exc:
            results.append(issue("plan-parity", "fail", f"Malformed plan: {type(exc).__name__}: {exc}", target))
        for name in ("legacy.json", "document.tex", "document.html", "document.pdf"):
            path = folder / name
            if not path.is_file():
                results.append(issue("generated-output", "blocked", f"Missing {name}", target))
            elif path.stat().st_size == 0:
                results.append(issue("generated-output", "fail", f"Empty {name}", target))
            else:
                data = path.read_bytes()
                plausible = (name != "document.pdf" or data.startswith(b"%PDF-") and b"%%EOF" in data[-2048:])
                plausible = plausible and (name != "document.html" or b"<html" in data.lower())
                plausible = plausible and (name != "document.tex" or b"\\begin{document}" in data)
                results.append(issue("generated-output", "pass" if plausible else "fail",
                                     f"{name}: {len(data)} bytes" if plausible else
                                     f"{name} has no recognizable format signature", target))
        legacy = folder / "legacy.json"
        if legacy.is_file() and legacy.stat().st_size:
            try:
                results.append(_compare_legacy(legacy, target))
                scope_result, checked = _compare_scope_translation(read_json(legacy), plan, target)
                nested_scope_count += checked
                if scope_result is not None:
                    results.append(scope_result)
            except (KeyError, TypeError, ValueError, AttributeError, IndexError) as exc:
                results.append(issue("legacy-presentation-parity", "fail",
                                     f"Malformed legacy export: {type(exc).__name__}: {exc}", target))
        try:
            results.append(_compare_traces(folder, target, len(snapshot(target)["entries"])))
        except (KeyError, TypeError, ValueError, AttributeError, IndexError) as exc:
            results.append(issue("renderer-trace", "fail",
                                 f"Malformed renderer trace: {type(exc).__name__}: {exc}", target))
    if not nested_scope_count:
        results.append(issue("nested-scope-parity", "blocked",
                             "No generated legacy theorem with two nested logical scopes was checked"))
    return results


def check_cli_contract() -> list[dict]:
    """Exercise the public CLI with hostile schema and literal fallback input."""
    env = os.environ.copy()
    env["PYTHONPATH"] = os.pathsep.join(filter(None, [str(ROOT / "python"), env.get("PYTHONPATH", "")]))
    liveverso = Path(os.environ.get("LEANPRINT_VERSO_PROJECT",
                                    "/home/jaume/Projects/Research/ChatGPT/LiveVerso/backend")).parent
    katex = liveverso / "node_modules/katex/dist/katex.js"
    css = liveverso / "node_modules/katex/dist/katex.min.css"
    if "KATEX_MODULE" not in env and katex.is_file():
        env["KATEX_MODULE"] = str(katex)
    if "KATEX_CSS" not in env and css.is_file():
        env["KATEX_CSS"] = str(css)
    command = [sys.executable, "-m", "leanprint", "render"]
    with tempfile.TemporaryDirectory(prefix="leanprint-acceptance-") as temporary:
        folder = Path(temporary)
        source = folder / "input.json"
        output = folder / "output.html"
        source.write_text(json.dumps({"schema": 999, "contractVersion": 1, "title": "schema probe", "blocks": [],
                                      "declarations": [], "assets": {}}), encoding="utf-8")
        bad = subprocess.run([*command, str(source), "--format", "html", "--output", str(output)],
                             cwd=ROOT, env=env, text=True, capture_output=True)
        if "No module named leanprint" in bad.stderr:
            return [issue("cli-schema", "blocked", "Python renderer CLI is not installed")]
        if bad.returncode == 0 or "schema" not in (bad.stdout + bad.stderr).lower():
            schema_result = issue("cli-schema", "fail", "Unknown schema did not yield a named diagnostic")
        else:
            schema_result = issue("cli-schema", "pass", "Unknown schema rejected with diagnostic")

        hostile = "<img src=x onerror=alert(1)> & Ω"
        source.write_text(json.dumps({"schema": 3, "contractVersion": 1,
                                      "title": "fallback probe", "assets": {},
                                      "blocks": [{"kind": "formula", "expr": {"tex": "",
                                                  "leanFallback": hostile, "references": []}}],
                                      "declarations": []}, ensure_ascii=False), encoding="utf-8")
        good = subprocess.run([*command, str(source), "--format", "html", "--output", str(output)],
                              cwd=ROOT, env=env, text=True, capture_output=True)
        if good.returncode:
            message = (good.stderr or good.stdout)[-400:]
            pending = ("Missing packaged HTML renderer" in message or
                       "Cannot find module 'katex'" in message or
                       "MODULE_NOT_FOUND" in message and "katex" in message)
            fallback_result = issue("html-fallback-escaping", "blocked" if pending else "fail",
                                    f"Fallback render unavailable: {message}" if pending else
                                    f"Fallback render failed: {message}")
        elif not output.is_file():
            fallback_result = issue("html-fallback-escaping", "fail", "CLI produced no HTML")
        else:
            html = output.read_text(encoding="utf-8")
            safe = "<img" not in html and "&lt;img" in html and "&amp;" in html and "Ω" in html
            fallback_result = issue("html-fallback-escaping", "pass" if safe else "fail",
                                    "Unknown Lean text preserved and HTML escaped" if safe else
                                    "Unknown Lean text was lost or rendered as active markup")
        return [schema_result, fallback_result]


if __name__ == "__main__":
    unittest.main()
