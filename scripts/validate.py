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
import time


ROOT = Path(__file__).resolve().parents[1]
TESTS = ROOT / "tests"
sys.path.insert(0, str(ROOT))


def load(name: str):
    path = TESTS / f"{name}.py"
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Cannot load {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def run_unit_gates() -> list[dict]:
    results = []
    modules = ["test_architecture", "test_acceptance"]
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


NATIVE_SUITES = (
    ("legacy-native-layout", "test_legacy_layout", "LegacyLayoutPorts", 25),
    ("native-section-pagination", "test_native_pagination", "NativePaginationTests", 5),
    ("native-alignment", "test_native_alignment", "NativeAlignmentTests", 1),
    ("native-article-specification", "test_article_spec", "ArticleSpecificationTests", 3),
)


def run_native_gate(name: str, module: str, case: str, expected_count: int) -> dict:
    """Require the complete suite through the production native renderer."""
    if not os.environ.get("LEANPRINT_NATIVE_COMMAND"):
        return {"gate": name, "status": "blocked",
                "detail": "LEANPRINT_NATIVE_COMMAND is unset; native rendering was not checked"}
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(getattr(load(module), case))
    stream = io.StringIO()
    previous_oracle = os.environ.pop("LEANPRINT_LAYOUT_ORACLE", None)
    try:
        outcome = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
    finally:
        if previous_oracle is not None:
            os.environ["LEANPRINT_LAYOUT_ORACLE"] = previous_oracle
    count = outcome.testsRun
    status = "blocked" if outcome.skipped else "pass" if outcome.wasSuccessful() and count == expected_count else "fail"
    return {"gate": name, "status": status, "tests": count,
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




# Only consumers of generated artifacts need an explicit producer check.
# Source compilation still resolves ordinary Lean imports through Builder.
CURRENT_PREREQUISITES = {
    "tests/test_heldout.py": ["tests/HeldOut.lean", "tests/HeldOutImported.lean"],
    **{f"tests/{name}.py": ["tests/HeldOut.lean"] for name in (
        "test_legacy_layout", "test_native_alignment", "test_native_logical_flow",
        "test_native_pagination", "test_article_spec")},
    "tests/printer_structure/verify_field_selection.py": ["tests/printer_structure/FieldSelection.lean"],
    "tests/printer_structure/verify_integration.py": ["tests/printer_structure/Integration.lean"],
    "tests/printer_structure/verify_predicate_export.py": ["tests/printer_structure/PredicateExport.lean"],
    "packages/verso/tests/NativeInteractive.lean": ["browser-assets"],
    "tests/native/check_browser.cjs": ["packages/verso/tests/NativeManual.lean",
                                       "packages/verso/tests/NativeBlog.lean", "native-slides"],
    "tests/native/check_interactive.cjs": ["packages/verso/tests/NativeInteractive.lean"],
    "browser-package_types": ["browser-assets"],
    "holder-browser": ["tests/presentation/HolderExtremum.lean"],
    "fidelity-navier-type": ["fidelity-target-exports"],
    "ckn-inheritance": ["fidelity-target-exports"],
}


def current_cases() -> dict[str, list[tuple[str, list[str]]]]:
    """Discover owned regressions; corpus snapshots retain their dedicated runner."""
    python = sys.executable
    cases: dict[str, list[tuple[str, list[str]]]] = {name: [] for name in
        ("lean", "native", "python", "browser", "corpus")}

    def add(suite: str, name: str, command: list[str]) -> None:
        cases[suite].append((name, command))

    def lean(suite: str, path: Path) -> None:
        relative = str(path.relative_to(ROOT))
        run = bool(re.search(r"^(?:unsafe\s+)?def main\b", path.read_text(), re.M))
        arguments = []
        if path.name == "Presentation.lean":
            arguments = [str(p) for p in sorted((TESTS / "contract").glob("valid-v[3456]*.json"))]
        elif path.name == "RenderTeX.lean":
            arguments = [str(ROOT / "output/current-tests/render-sample.tex")]
        add(suite, relative, ["lean", *(["--run"] if run else []), relative, *arguments])

    for path in sorted(TESTS.rglob("*.lean")):
        if path.relative_to(TESTS).parts[0] not in {"corpus", "support", "reference"}:
            lean("lean", path)
    for path in sorted((ROOT / "examples/papers").glob("*.lean")):
        lean("lean", path)
    for path in sorted((ROOT / "packages/proofwidgets/tests").glob("*.lean")):
        lean("lean", path)
    add("native", "browser-assets", ["node", "scripts/build_browser_runtime.mjs"])
    for path in sorted((ROOT / "packages/verso/tests").glob("*.lean")):
        lean("native", path)
    add("native", "native-slides", [python, "tests/native/slides.py"])
    native_tests = {"test_legacy_layout", "test_native_alignment", "test_native_embedding",
                    "test_native_logical_flow", "test_native_pagination", "test_article_spec",
                    "test_tex_template"}
    for path in sorted([*TESTS.glob("test_*.py"), *(TESTS / "tooling").glob("test_*.py")]):
        if path.stem == "test_legacy_behaviors":
            continue  # run_corpus owns fresh inputs and all four ported classes.
        suite = "native" if path.stem in native_tests else "python"
        command = [python, str(path.relative_to(ROOT))] if path.stem in {
            "test_render", "test_heldout"} else [python, "-m", "unittest", ".".join(path.relative_to(ROOT).with_suffix("").parts)]
        add(suite, str(path.relative_to(ROOT)), command)
    for path in sorted((TESTS / "printer_structure").glob("verify_*.py")):
        if path.name != "verify_ckn_inheritance.py":  # historical eight-target gate
            add("python", str(path.relative_to(ROOT)), [python, str(path.relative_to(ROOT))])
    add("native", "native-cli", [python, "-c",
        "import json,sys; from tests.support.acceptance import check_cli_contract; "
        "rows=check_cli_contract(); print(json.dumps(rows)); "
        "sys.exit(0 if all(r['status']=='pass' for r in rows) else 1)"])
    add("browser", "live-compiler-integration", ["npm", "run", "test:live-integration", "--prefix", "web"])
    add("browser", "browser-unit", ["npm", "test", "--prefix", "web"])
    for name in ("mount", "wrapping", "fonts", "package_types"):
        add("browser", f"browser-{name}", ["node", f"tests/browser/{name}.mjs"])
    add("browser", "holder-browser", ["node", "tests/browser/holder.mjs",
        "output/current-tests/holder-plan.json", "output/current-tests/holder-browser"])
    for name in ("check_parity", "check_presentation_parity"):
        add("browser", name, ["node", f"tests/contract/{name}.mjs"])
    for path in sorted((TESTS / "native").glob("*.cjs")):
        add("native", str(path.relative_to(ROOT)), ["node", str(path.relative_to(ROOT))])
    add("corpus", "frozen-corpus", [python, "scripts/run_corpus.py"])
    add("corpus", "legacy-web", ["node", "--test", "tests/test_legacy_web.mjs"])
    add("corpus", "fidelity-target-exports", [python, "scripts/targets.py",
        "ckn-expressions", "navier-stokes", "--export-only"])
    add("corpus", "fidelity-kernel", [python, "tests/fidelity/run.py"])
    add("corpus", "fidelity-navier-type", [python, "tests/fidelity/check_navier_type.py"])
    add("corpus", "ckn-inheritance", [python, "tests/printer_structure/verify_ckn_inheritance.py"])
    # Selecting a suite alone still generates its inputs. A combined run
    # deduplicates these named cases, so fixtures execute exactly once.
    by_name = {name: (name, command) for group in cases.values() for name, command in group}
    dependencies = {
        "python": ["tests/HeldOut.lean", "tests/HeldOutImported.lean",
                   "tests/printer_structure/FieldSelection.lean",
                   "tests/printer_structure/Integration.lean",
                   "tests/printer_structure/PredicateExport.lean"],
        "native": ["tests/HeldOut.lean"],
        "browser": ["browser-assets", "tests/presentation/HolderExtremum.lean"],
    }
    for suite, names in dependencies.items():
        cases[suite] = [by_name[name] for name in names] + cases[suite]
    return cases


def run_current(suites: list[str], *, list_only: bool = False) -> list[dict]:
    """Run existing tests, retaining complete logs and failing on every skip."""
    registry = current_cases()
    selected = list(registry) if "all" in suites else list(dict.fromkeys(suites))
    cases = list(dict((case[0], case) for suite in selected for case in registry[suite]).values())
    if "corpus" in selected:
        # The complete corpus gate runs these exact classes with a fresh HeldOut
        # seed and verifies their counts. Keep them in standalone native runs.
        cases = [case for case in cases if case[0] not in {
            "tests/test_legacy_layout.py", "tests/test_native_pagination.py"}]
    if list_only:
        for name, command in cases:
            print(f"{name}\t{json.dumps(command)}")
        return []

    import build
    from validation_environment import with_optional_tex_runtime
    output = ROOT / "output/current-tests"
    output.mkdir(parents=True, exist_ok=True)
    builder = build.Builder()
    env = with_optional_tex_runtime(builder.env, ROOT)
    env["PYTHONPATH"] = os.pathsep.join(filter(None, [str(ROOT), env.get("PYTHONPATH", "")]))
    env["LEANPRINT_NATIVE_COMMAND"] = json.dumps(["lean", "--run", "packages/verso/Main.lean"])
    env["LEANPRINT_EMBEDDING_COMMAND"] = json.dumps(["lean", "--run", "packages/verso/tests/TeXEmbedding.lean"])
    env["LEANPRINT_TEMPLATE_COMMAND"] = json.dumps(["lean", "--run", "packages/verso/tests/TeXTemplate.lean"])
    env["LEANPRINT_PRESENTATION_COMMAND"] = json.dumps(["lean", "--run", "tests/Presentation.lean"])
    env["LEANPRINT_HOLDER_PLAN"] = str(output / "holder-plan.json")
    builder.env = env
    # These use the same cache as every current fixture, never a copied build.
    preparations = [ROOT / "packages/verso/Main.lean", ROOT / "scripts/Convert.lean",
                    ROOT / "packages/verso/tests/TeXEmbedding.lean",
                    ROOT / "packages/verso/tests/TeXTemplate.lean"]
    checks = []
    outcomes: dict[str, str] = {}
    for index, (name, command) in enumerate(cases):
        log = output / f"{index:03d}-{re.sub(r'[^A-Za-z0-9_.-]', '-', name)}.log"
        start = time.monotonic()
        log.write_text("")
        print(f"RUN     {name}: {log.relative_to(ROOT)}", flush=True)
        unavailable = [producer for producer in CURRENT_PREREQUISITES.get(name, [])
                       if outcomes.get(producer) != "pass"]
        if unavailable:
            detail = "Required fresh producers did not pass: " + ", ".join(unavailable)
            log.write_text(detail + "\n")
            checks.append({"gate": name, "status": "blocked", "detail": detail,
                           "command": command, "log": str(log.relative_to(ROOT)), "seconds": 0})
            outcomes[name] = "blocked"
            print(f"BLOCKED {name}: {detail}", flush=True)
            continue
        try:
            sources = [ROOT / arg for arg in command if arg.endswith(".lean")]
            if name.startswith("tests/test_native_") or name in {
                "tests/test_legacy_layout.py", "tests/test_article_spec.py", "native-cli"}:
                sources.extend(preparations)
            elif name == "tests/test_conversion_policy.py":
                sources.append(ROOT / "scripts/Convert.lean")
            elif name == "tests/test_tex_template.py":
                sources.append(ROOT / "packages/verso/tests/TeXTemplate.lean")
            elif name == "check_parity":
                sources.append(ROOT / "packages/verso/Main.lean")
            elif name == "check_presentation_parity":
                sources.append(ROOT / "tests/Presentation.lean")
            elif name == "fidelity-kernel":
                for module in ("Math", "AnalysisDefsTargets.CKN", "AnalysisDefsTargets.Heat", "AnalysisDefsTargets.KdV"):
                    builder.module(module)
            elif name == "live-compiler-integration":
                builder.module("LeanPrint.Compile")
                builder.module("tests.support.OpenPropositionFixture")
                builder.module("LeanTeX.Builtins")
            for source in sources:
                for module in build.imports(source):
                    builder.module(module)
            with log.open("w") as stream:
                result = subprocess.run(command, cwd=ROOT, env=env, text=True,
                                        stdout=stream, stderr=subprocess.STDOUT, timeout=1800)
            observed = log.read_text()
            missing = result.returncode != 0 and any(token in observed for token in (
                "BLOCKED:", "ModuleNotFoundError:", "Cannot find module",
                "Executable doesn't exist", "Host system is missing dependencies to run browsers",
                "Missing source/dependency module", '"status": "blocked"'))
            skipped = bool(re.search(r"\bskipped=[1-9]|(?:#|ℹ) skipped [1-9]", observed))
            status = "blocked" if missing or skipped else "pass" if result.returncode == 0 else "fail"
            row = {"gate": name, "status": status, "exitCode": result.returncode,
                   "log": str(log.relative_to(ROOT)), "command": command}
        except (OSError, RuntimeError, subprocess.TimeoutExpired) as error:
            status = "blocked" if isinstance(error, FileNotFoundError) or "Missing source/dependency" in str(error) else "fail"
            with log.open("a") as stream:
                stream.write(str(error) + "\n")
            row = {"gate": name, "status": status, "log": str(log.relative_to(ROOT)),
                   "detail": str(error), "command": command}
        row["seconds"] = round(time.monotonic() - start, 3)
        checks.append(row)
        outcomes[name] = row["status"]
        print(f"{row['status'].upper():7} {name} ({row['seconds']:.1f}s): {log.relative_to(ROOT)}", flush=True)
    return checks

def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--quick", action="store_true", help="Architecture and corpus only")
    mode.add_argument("--full", action="store_true", help="All acceptance gates")
    mode.add_argument("--suite", action="append", choices=["lean", "native", "python", "browser", "corpus", "all"],
                      help="Run current code tests; repeat for selected suites, or use all")
    parser.add_argument("--list", action="store_true", help="List selected current tests without building")
    parser.add_argument("--output-root", type=Path, default=ROOT / "output/targets")
    parser.add_argument("--visual-review", type=Path, default=ROOT / "output/acceptance/visual-review.json")
    parser.add_argument("--matrix", type=Path, default=ROOT / "output/acceptance/matrix.json")
    parser.add_argument("--report", type=Path, help="Also write the JSON result to this path")
    args = parser.parse_args()

    if args.list and not args.suite:
        parser.error("--list requires --suite")
    if args.suite:
        try:
            checks = run_current(args.suite, list_only=args.list)
        except ValueError as error:
            parser.error(str(error))
        if args.list:
            return 0
    else:
        checks = run_unit_gates()
    if args.full:
        checks.append(run_web_corpus_gate())
        checks.extend(run_native_gate(*suite) for suite in NATIVE_SUITES)
        from tests.support import acceptance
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
    report = {"schema": 1, "mode": "current" if args.suite else "full" if args.full else "quick", "status": verdict,
              "counts": counts, "diagnosticCounts": diagnostic_counts, "checks": checks}
    serialized = json.dumps(report, ensure_ascii=False, indent=2) + "\n"
    print(serialized, end="")
    if args.suite and args.report is None:
        args.report = ROOT / "output/current-tests/report.json"
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(serialized, encoding="utf-8")
    return 1 if verdict == "fail" else 2 if verdict == "blocked" else 0


if __name__ == "__main__":
    sys.exit(main())
