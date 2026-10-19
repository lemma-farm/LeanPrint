#!/usr/bin/env python3
"""Run static or full acceptance gates and emit an honest JSON verdict.

Quick mode proves only source architecture and pinned corpus integrity. Full
mode also requires the eight real exported targets and independently recorded
renderer traces. Missing prerequisites are BLOCKED, never silently skipped.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import shutil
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


def run_native_pagination_gate() -> dict:
    """Require focused production section/page-boundary and running-head probes."""
    name = "native-section-pagination"
    if not os.environ.get("LEANPRINT_NATIVE_COMMAND"):
        return {"gate": name, "status": "blocked",
                "detail": "LEANPRINT_NATIVE_COMMAND is unset; native PDF pagination was not checked"}
    module = load("test_native_pagination")
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(module.NativePaginationTests)
    stream = io.StringIO()
    outcome = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
    count = outcome.testsRun
    status = "blocked" if outcome.skipped else "pass" if outcome.wasSuccessful() and count == 5 else "fail"
    return {"gate": name, "status": status, "tests": count,
            "failures": len(outcome.failures), "errors": len(outcome.errors),
            "skipped": len(outcome.skipped), "detail": stream.getvalue().strip()}


def run_native_alignment_gate() -> dict:
    """Keep LaTeX positioning in the canonical native/PDF path."""
    name = "native-alignment"
    if not os.environ.get("LEANPRINT_NATIVE_COMMAND"):
        return {"gate": name, "status": "blocked",
                "detail": "LEANPRINT_NATIVE_COMMAND is unset; native alignment was not checked"}
    module = load("test_native_alignment")
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(module.NativeAlignmentTests)
    stream = io.StringIO()
    outcome = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
    count = outcome.testsRun
    status = "blocked" if outcome.skipped else "pass" if outcome.wasSuccessful() and count == 1 else "fail"
    return {"gate": name, "status": status, "tests": count,
            "failures": len(outcome.failures), "errors": len(outcome.errors),
            "skipped": len(outcome.skipped), "detail": stream.getvalue().strip()}


def run_article_specification_gate() -> dict:
    """Check shared editorial policy and physical settings through the CLI."""
    name = "native-article-specification"
    if not os.environ.get("LEANPRINT_NATIVE_COMMAND"):
        return {"gate": name, "status": "blocked",
                "detail": "LEANPRINT_NATIVE_COMMAND is unset; article settings were not checked"}
    module = load("test_article_spec")
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(module.ArticleSpecificationTests)
    stream = io.StringIO()
    outcome = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
    status = "blocked" if outcome.skipped else "pass" if outcome.wasSuccessful() and outcome.testsRun == 3 else "fail"
    return {"gate": name, "status": status, "tests": outcome.testsRun,
            "failures": len(outcome.failures), "errors": len(outcome.errors),
            "skipped": len(outcome.skipped), "detail": stream.getvalue().strip()}


SHA256 = re.compile(r"^[0-9a-f]{64}$")


def _file_sha256(path: Path) -> str:
    hashed = hashlib.sha256()
    with path.open("rb") as source:
        for chunk in iter(lambda: source.read(1024 * 1024), b""):
            hashed.update(chunk)
    return hashed.hexdigest()


def _reviewed_png(path_text: object, sha: object) -> str | None:
    if not isinstance(path_text, str) or not path_text:
        return "missing screenshot path"
    if not isinstance(sha, str) or SHA256.fullmatch(sha) is None:
        return "missing screenshot SHA-256"
    path = Path(path_text)
    if not path.is_absolute():
        path = ROOT / path
    try:
        if not path.is_file() or path.stat().st_size < 8:
            return f"missing or empty screenshot {path_text}"
        with path.open("rb") as source:
            if source.read(8) != b"\x89PNG\r\n\x1a\n":
                return f"screenshot is not PNG: {path_text}"
        if _file_sha256(path) != sha:
            return f"screenshot hash differs: {path_text}"
    except OSError as exc:
        return f"screenshot changed during inspection: {path_text}: {exc}"
    return None


def _pdf_page_count(path: Path) -> int:
    """Read the final PDF's actual page tree with the local Poppler runtime."""
    local = ROOT / ".local/tex-runtime/usr/bin/pdfinfo"
    executable = str(local) if local.is_file() else shutil.which("pdfinfo")
    if not executable:
        raise OSError("pdfinfo is unavailable for the all-page visual audit")
    env = os.environ.copy()
    local_libs = [ROOT / ".local/tex-runtime/usr/lib/x86_64-linux-gnu",
                  ROOT / ".local/browser-libs/usr/lib/x86_64-linux-gnu"]
    libraries = [str(folder) for folder in local_libs if folder.is_dir()]
    if env.get("LD_LIBRARY_PATH"):
        libraries.append(env["LD_LIBRARY_PATH"])
    if libraries:
        env["LD_LIBRARY_PATH"] = os.pathsep.join(libraries)
    result = subprocess.run([executable, str(path.resolve())], cwd=ROOT, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, timeout=15, check=False)
    match = re.search(r"^Pages:\s*(\d+)\s*$", result.stdout, re.MULTILINE)
    if result.returncode or match is None:
        raise ValueError(f"pdfinfo could not read {path}: {result.stdout[-250:]}")
    return int(match.group(1))


def visual_review_gate(review_path: Path, targets: tuple[str, ...],
                       output_root: Path = ROOT / "output/targets") -> dict:
    if not review_path.is_file():
        return {"gate": "visual-review", "status": "blocked",
                "detail": f"Missing inspected PDF and narrow/wide HTML review record: {review_path}"}
    try:
        review = json.loads(review_path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
        return {"gate": "visual-review", "status": "fail", "detail": f"Invalid review JSON: {exc}"}
    if not isinstance(review, dict) or not isinstance(review.get("targets"), dict):
        return {"gate": "visual-review", "status": "fail",
                "detail": "Review must contain a targets object"}
    entries = review.get("targets", {})
    defects = []
    missing = []
    for target in targets:
        entry = entries.get(target, {})
        if not isinstance(entry, dict):
            defects.append(f"{target}: review entry is not an object")
            continue
        if entry.get("status") != "pass":
            defects.append(f"{target}: no passing inspection")
        target_root = output_root / target
        source_paths = {"pdf": target_root / "document.pdf",
                        "htmlNarrow": target_root / "document.html",
                        "htmlWide": target_root / "document.html"}
        for view, source in source_paths.items():
            evidence = entry.get(view)
            if not isinstance(evidence, dict):
                defects.append(f"{target}: {view} evidence is not an object")
                continue
            if evidence.get("inspected") is not True:
                defects.append(f"{target}: {view} was not inspected")
            try:
                if not source.is_file() or source.stat().st_size == 0:
                    missing.append(f"{target}: missing final {source.name}")
                    continue
                actual_source_sha = _file_sha256(source)
            except OSError as exc:
                defects.append(f"{target}: final {source.name} changed during review: {exc}")
                continue
            source_field = "sourcePdfSha256" if view == "pdf" else "sourceHtmlSha256"
            recorded = evidence.get(source_field)
            if not isinstance(recorded, str) or SHA256.fullmatch(recorded) is None:
                defects.append(f"{target}: {view} lacks {source_field}")
            elif recorded != actual_source_sha:
                defects.append(f"{target}: {view} inspects a stale {source.name}")
            screenshot_error = _reviewed_png(evidence.get("path"), evidence.get("sha256"))
            if screenshot_error:
                defects.append(f"{target}: {view} {screenshot_error}")
            if view != "pdf":
                if not isinstance(evidence.get("inspection"), str) or not evidence["inspection"].strip():
                    defects.append(f"{target}: {view} lacks a reviewer finding")
                if evidence.get("scopeScreenshot") is not None:
                    scope_error = _reviewed_png(evidence.get("scopeScreenshot"),
                                                evidence.get("scopeScreenshotSha256"))
                    if scope_error:
                        defects.append(f"{target}: {view} scope {scope_error}")
                if evidence.get("bottomScreenshot") is not None:
                    bottom_error = _reviewed_png(evidence.get("bottomScreenshot"),
                                                 evidence.get("bottomScreenshotSha256"))
                    if bottom_error:
                        defects.append(f"{target}: {view} bottom {bottom_error}")
                for collection, label, required_target, missing_detail in (
                        ("iotaScreenshots", "iota", "navier-stokes",
                         "lacks the two reviewed ι fallbacks"),
                        ("setBuilderScreenshots", "set-builder", "coarse-de-giorgi",
                         "lacks the two reviewed set-builder regions")):
                    listed = evidence.get(collection)
                    if target == required_target and listed is None:
                        defects.append(f"{target}: {view} {missing_detail}")
                    if listed is None:
                        continue
                    if (not isinstance(listed, list) or
                            (target == required_target and len(listed) != 2)):
                        defects.append(f"{target}: {view} {label} screenshot inventory is invalid")
                        continue
                    names = []
                    for item in listed:
                        if not isinstance(item, dict) or not isinstance(
                                item.get("declarationId"), str) or not item["declarationId"]:
                            defects.append(f"{target}: {view} {label} item lacks declaration identity")
                            continue
                        names.append(item["declarationId"])
                        image_error = _reviewed_png(item.get("path"), item.get("sha256"))
                        if image_error:
                            defects.append(f"{target}: {view} {label} {image_error}")
                    if len(names) != len(set(names)):
                        defects.append(f"{target}: {view} repeats a {label} declaration")
                continue
            count = evidence.get("pageCount")
            raster = evidence.get("rasterPages")
            inspected = evidence.get("inspectedPages")
            if not isinstance(count, int) or count < 1 or isinstance(count, bool):
                defects.append(f"{target}: PDF pageCount is invalid")
                continue
            try:
                actual_count = _pdf_page_count(source)
            except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
                defects.append(f"{target}: final PDF page tree unavailable: {exc}")
                continue
            if count != actual_count:
                defects.append(f"{target}: reviewed {count} of {actual_count} PDF pages")
            if (not isinstance(raster, list) or len(raster) != count or
                    [page.get("page") if isinstance(page, dict) else None for page in raster]
                    != list(range(1, count + 1))):
                defects.append(f"{target}: raster page inventory is incomplete or unordered")
                continue
            if inspected != list(range(1, count + 1)):
                defects.append(f"{target}: not every PDF page was inspected")
            if evidence.get("path") != raster[0].get("path") or \
                    evidence.get("sha256") != raster[0].get("sha256"):
                defects.append(f"{target}: PDF preview is not the first reviewed raster page")
            for page in raster:
                screenshot_error = _reviewed_png(page.get("path"), page.get("sha256"))
                if screenshot_error:
                    defects.append(f"{target}: PDF page {page['page']} {screenshot_error}")
            if not isinstance(evidence.get("finding"), str) or not evidence["finding"].strip():
                defects.append(f"{target}: PDF lacks a reviewer finding")
    if defects:
        return {"gate": "visual-review", "status": "fail", "detail": "; ".join(defects[:12])}
    if missing:
        return {"gate": "visual-review", "status": "blocked", "detail": "; ".join(missing[:12])}
    return {"gate": "visual-review", "status": "pass",
            "detail": f"Inspected PDF and narrow/wide HTML evidence for {len(targets)} targets"}


def reproducibility_gate(output_root: Path,
                         report_path: Path = ROOT / "output/acceptance/reproducibility.json",
                         run_paths: tuple[Path, Path] | None = None) -> dict:
    """Bind A20 to two fresh runs and the *currently present* target bytes."""
    gate = "A20"
    if not report_path.is_file():
        return {"gate": gate, "status": "fail",
                "detail": f"A20 says PASS but comparator report is missing: {report_path}"}
    try:
        report = json.loads(report_path.read_text(encoding="utf-8"))
        if not isinstance(report, dict) or report.get("schema") != 1:
            raise ValueError("Comparator report is not schema 1")
        runs = report.get("runs")
        if not isinstance(runs, list) or len(runs) != 2 or \
                any(not isinstance(item, str) or not item for item in runs):
            raise ValueError("Comparator report does not identify two run reports")
        recorded_paths = [(Path(item) if Path(item).is_absolute() else ROOT / item).resolve()
                          for item in runs]
        required_paths = run_paths or (
            ROOT / "output/acceptance/targets-final-first.json",
            ROOT / "output/acceptance/targets-repeat.json",
        )
        required_paths = [path.resolve() for path in required_paths]
        if recorded_paths != required_paths:
            raise ValueError("Comparator report names different runs than the final A20 pair")
        first, second = (json.loads(path.read_text(encoding="utf-8")) for path in recorded_paths)
        spec = importlib.util.spec_from_file_location("leanprint_repro_oracle",
                                                   ROOT / "scripts/compare_runs.py")
        if spec is None or spec.loader is None:
            raise ValueError("Cannot load reproducibility oracle")
        oracle = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(oracle)
        recomputed = oracle.compare(first, second)
        if (report.get("status") != "pass" or recomputed.get("status") != "pass" or
                report.get("issues") != recomputed.get("issues") or
                report.get("targets") != recomputed.get("targets")):
            raise ValueError("Comparator result is stale or the fresh runs do not agree")
        checked = 0
        for target in oracle.REQUIRED_TARGETS:
            products = second["targets"][target]["artifacts"]
            for artifact in oracle.ARTIFACTS:
                product = output_root / target / artifact
                recorded = products[artifact]
                if (not product.is_file() or product.stat().st_size != recorded["bytes"] or
                        _file_sha256(product) != recorded["sha256"]):
                    raise ValueError(f"Current {target}/{artifact} differs from second fresh run")
                checked += 1
    except (OSError, KeyError, TypeError, ValueError, UnicodeDecodeError,
            json.JSONDecodeError) as exc:
        return {"gate": gate, "status": "fail",
                "detail": f"A20 reproducibility evidence invalid: {exc}"}
    return {"gate": gate, "status": "pass",
            "detail": f"Two fresh ten-target reports agree; {checked} current artifact hashes match"}


def matrix_gates(path: Path, output_root: Path = ROOT / "output/targets") -> list[dict]:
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
        if gate == "A20" and status == "pass":
            verified = reproducibility_gate(output_root)
            results[-1]["status"] = verified["status"]
            results[-1]["detail"] = verified["detail"]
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
        checks.append(run_native_pagination_gate())
        checks.append(run_native_alignment_gate())
        checks.append(run_article_specification_gate())
        acceptance = load("test_acceptance")
        checks.extend(acceptance.check_generated(args.output_root))
        checks.extend(acceptance.check_cli_contract())
        checks.append(visual_review_gate(args.visual_review, acceptance.TARGETS,
                                         args.output_root))
        checks.extend(matrix_gates(args.matrix, args.output_root))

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
