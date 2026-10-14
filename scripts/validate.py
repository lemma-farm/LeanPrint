#!/usr/bin/env python3
"""Run static or full acceptance gates and emit an honest JSON verdict.

Quick mode proves only source architecture and pinned corpus integrity. Full
mode also requires the eight real exported targets and independently recorded
renderer traces. Missing prerequisites are BLOCKED, never silently skipped.
"""
from __future__ import annotations

import argparse
import importlib.util
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest


ROOT = Path(__file__).resolve().parents[1]
TESTS = ROOT / "tests"


def load(name: str):
    path = TESTS / f"{name}.py"
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Cannot load {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def run_unit_gates(*, include_install: bool = False) -> list[dict]:
    results = []
    modules = ["test_architecture", "test_acceptance"]
    if include_install:
        modules.append("test_install")
    for name in modules:
        module = load(name)
        suite = unittest.defaultTestLoader.loadTestsFromModule(module)
        # The acceptance module's generated checks are invoked only in full
        # mode; its unittest class validates immutable source fixtures.
        stream = io.StringIO()
        outcome = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
        detail = stream.getvalue().strip()
        status = "pass" if outcome.wasSuccessful() and not outcome.skipped else "fail"
        results.append({"gate": name, "status": status, "tests": outcome.testsRun,
                        "failures": len(outcome.failures), "errors": len(outcome.errors),
                        "skipped": len(outcome.skipped), "detail": detail})
    return results


def run_web_corpus_gate() -> dict:
    """Run the independent portable ports of the frozen LiveVerso web tests."""
    command = ["node", "--test", "tests/test_legacy_web.mjs"]
    try:
        result = subprocess.run(command, cwd=ROOT, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                check=False, timeout=120)
    except FileNotFoundError:
        return {"gate": "legacy-web-corpus", "status": "blocked",
                "detail": "Node is unavailable; the 65-test migration ledger and browser ports were not run"}
    except subprocess.TimeoutExpired as exc:
        return {"gate": "legacy-web-corpus", "status": "fail",
                "detail": f"Web corpus suite timed out after {exc.timeout} seconds"}
    return {"gate": "legacy-web-corpus", "status": "pass" if result.returncode == 0 else "fail",
            "command": " ".join(command), "exitCode": result.returncode,
            "detail": result.stdout.strip()}


def run_native_layout_gate() -> dict:
    """Require real native execution of each frozen TeX/PDF layout port."""
    name = "legacy-native-layout"
    if not os.environ.get("LEANPRINT_NATIVE_COMMAND"):
        return {"gate": name, "status": "blocked",
                "detail": "LEANPRINT_NATIVE_COMMAND is unset; Python oracle results are not native layout evidence"}
    module = load("test_legacy_layout")
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(module.LegacyLayoutPorts)
    stream = io.StringIO()
    previous_oracle = os.environ.pop("LEANPRINT_LAYOUT_ORACLE", None)
    try:
        outcome = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
    finally:
        if previous_oracle is not None:
            os.environ["LEANPRINT_LAYOUT_ORACLE"] = previous_oracle
    count = outcome.testsRun
    status = "blocked" if outcome.skipped else "pass" if outcome.wasSuccessful() and count == 25 else "fail"
    return {"gate": name, "status": status, "tests": count,
            "failures": len(outcome.failures), "errors": len(outcome.errors),
            "skipped": len(outcome.skipped), "detail": stream.getvalue().strip()}


def visual_review_gate(review_path: Path, targets: tuple[str, ...]) -> dict:
    if not review_path.is_file():
        return {"gate": "visual-review", "status": "blocked",
                "detail": f"Missing inspected PDF and narrow/wide HTML review record: {review_path}"}
    try:
        review = json.loads(review_path.read_text(encoding="utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        return {"gate": "visual-review", "status": "fail", "detail": f"Invalid review JSON: {exc}"}
    if not isinstance(review, dict) or not isinstance(review.get("targets"), dict):
        return {"gate": "visual-review", "status": "fail",
                "detail": "Review must contain a targets object"}
    entries = review.get("targets", {})
    defects = []
    for target in targets:
        entry = entries.get(target, {})
        if not isinstance(entry, dict):
            defects.append(f"{target}: review entry is not an object")
            continue
        if entry.get("status") != "pass":
            defects.append(f"{target}: no passing inspection")
        for view in ("pdf", "htmlNarrow", "htmlWide"):
            evidence = entry.get(view, {})
            if not isinstance(evidence, dict) or not isinstance(evidence.get("path", ""), str):
                defects.append(f"{target}: {view} evidence is not an object with a path")
                continue
            path = ROOT / evidence.get("path", "")
            if not evidence.get("inspected") or not path.is_file() or path.stat().st_size == 0:
                defects.append(f"{target}: {view} lacks inspected local evidence")
    if defects:
        return {"gate": "visual-review", "status": "fail", "detail": "; ".join(defects[:12])}
    return {"gate": "visual-review", "status": "pass",
            "detail": f"Inspected PDF and narrow/wide HTML evidence for {len(targets)} targets"}


def matrix_gates(path: Path) -> list[dict]:
    """Do not equate this automated subset with the whole A01–A22 contract."""
    ids = [f"A{i:02d}" for i in range(1, 23)]
    if not path.is_file():
        return [{"gate": gate, "status": "blocked", "detail": f"Missing acceptance matrix {path}"}
                for gate in ids]
    try:
        raw = json.loads(path.read_text(encoding="utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        return [{"gate": "acceptance-matrix", "status": "fail", "detail": f"Invalid JSON: {exc}"}]
    if not isinstance(raw, dict):
        return [{"gate": "acceptance-matrix", "status": "fail",
                 "detail": "Matrix must be an object containing gates"}]
    entries = raw.get("gates", raw)
    if not isinstance(entries, dict):
        return [{"gate": "acceptance-matrix", "status": "fail", "detail": "Expected a gates object"}]
    results = []
    for gate in ids:
        entry = entries.get(gate)
        if not isinstance(entry, dict):
            results.append({"gate": gate, "status": "blocked", "detail": "No gate record"})
            continue
        state = str(entry.get("status", "UNTESTED")).upper()
        status = "pass" if state == "PASS" else "fail" if state == "FAIL" else "blocked"
        required = ("command", "environment", "artifact", "observedResult", "limitations")
        missing = [key for key in required if not entry.get(key)]
        if state == "PASS" and missing:
            status = "fail"
        detail = entry.get("observedResult", "No observed result")
        if missing:
            detail = f"{detail}; missing evidence: {', '.join(missing)}"
        results.append({"gate": gate, "status": status, "detail": detail,
                        "recordedStatus": state})
    return results


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--quick", action="store_true", help="Architecture and corpus only")
    mode.add_argument("--full", action="store_true", help="All acceptance gates")
    parser.add_argument("--output-root", type=Path, default=ROOT / "output/targets")
    parser.add_argument("--visual-review", type=Path, default=ROOT / "output/acceptance/visual-review.json")
    parser.add_argument("--matrix", type=Path, default=ROOT / "output/acceptance/matrix.json")
    parser.add_argument("--report", type=Path, help="Also write the JSON result to this path")
    args = parser.parse_args()

    checks = run_unit_gates(include_install=args.full)
    if args.full:
        checks.append(run_web_corpus_gate())
        checks.append(run_native_layout_gate())
        acceptance = load("test_acceptance")
        checks.extend(acceptance.check_generated(args.output_root))
        checks.extend(acceptance.check_cli_contract())
        checks.append(visual_review_gate(args.visual_review, acceptance.TARGETS))
        checks.extend(matrix_gates(args.matrix))

    # Historical whole-entry JSON hashes are reported for archaeology, but
    # schema additions are judged by the independent migration-fidelity gate.
    # A diagnostic must never turn a real failure into a pass, nor block a
    # release when all required semantic, source and consumer checks pass.
    release_checks = [row for row in checks if not row.get("diagnosticOnly")]
    diagnostics = [row for row in checks if row.get("diagnosticOnly")]
    counts = {status: sum(row["status"] == status for row in release_checks)
              for status in ("pass", "fail", "blocked")}
    diagnostic_counts = {status: sum(row["status"] == status for row in diagnostics)
                         for status in ("pass", "fail", "blocked")}
    verdict = "fail" if counts["fail"] else "blocked" if counts["blocked"] else "pass"
    report = {"schema": 1, "mode": "full" if args.full else "quick", "status": verdict,
              "counts": counts, "diagnosticCounts": diagnostic_counts, "checks": checks}
    serialized = json.dumps(report, ensure_ascii=False, indent=2) + "\n"
    print(serialized, end="")
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(serialized, encoding="utf-8")
    return 1 if verdict == "fail" else 2 if verdict == "blocked" else 0


if __name__ == "__main__":
    sys.exit(main())
