#!/usr/bin/env python3
"""Run exact copied Lean regressions and new schema-3 bridge assertions.

This runner uses scripts/build.py, whose source map resolves modules in this
repository and excludes AnalysisDefs' old LeanPrint build output. It writes only
to this repository's output/ tree. A missing prerequisite is reported BLOCKED;
a regression is FAIL. No fixture is silently skipped.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

import build as build_harness
from validation_environment import with_optional_tex_runtime


ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "tests/corpus/manifest.json"
OUTPUT = ROOT / "output/acceptance"
PLAN_PROBE = ROOT / "tests/corpus/adaptations/PlanProbe.lean"
INVALID_TEMPLATE = ROOT / "tests/corpus/adaptations/InvalidTemplate.lean"
COMPANION_GENERATOR = ROOT / "tests/corpus/adaptations/generate.py"
FB06_LEDGER = ROOT / "tests/corpus/adaptations/fb06.json"
PLAN_INPUTS = {
    "renderer-tests": ROOT / "output/pdf/renderer-tests.json",
    "ckn-expressions": ROOT / "output/pdf/ckn-expressions.json",
    "reference-tests": ROOT / "output/pdf/reference-tests.json",
    "ckn-reference": ROOT / "output/pdf/ckn-reference.json",
    "nested-assumption-probe": ROOT / "tests/corpus/adaptations/nested-assumption.schema2.json",
}
FRESH_OUTPUTS = {
    "Renderer.lean": ROOT / "output/pdf/renderer-tests.json",
    "Reference.lean": ROOT / "output/pdf/reference-tests.json",
    "PredicateScope.lean": ROOT / "output/predicate-scope.json",
}

BRIDGE_MAIN = r'''import LeanPrint.Bridge.Legacy
import LeanPrint.Core.Plan

open Lean LeanPrint.Core

def main (args : List String) : IO UInt32 := do
  let some source := args.head? | IO.eprintln "Missing legacy JSON path"; return 2
  let data ← IO.FS.readFile source
  let .ok json := Json.parse data | IO.eprintln "Invalid JSON"; return 2
  match LeanPrint.Bridge.Legacy.anyDocument json with
  | .error message =>
      IO.eprintln s!"Legacy document ingress rejected the input: {message}"
      return 2
  | .ok document =>
      IO.println (plan document).toJson.compress
      return 0
'''


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compiler_fingerprint() -> str:
    """Detect edits to the actual fixture/bridge import closure, not idle adapters."""
    files = {ROOT / "scripts/build.py", ROOT / "scripts/migration_sources.py",
             ROOT / "scripts/validation_environment.py",
             ROOT / "scripts/run_corpus.py",
             ROOT / "tests/test_legacy_behaviors.py", ROOT / "python/leanprint/render_tex.py",
             ROOT / "tests/test_legacy_layout.py", ROOT / "tests/test_native_pagination.py",
             ROOT / "packages/verso/Main.lean",
             ROOT / "tests/HeldOut.lean",
             MANIFEST, ROOT / "tests/corpus/python_migration.json",
             PLAN_PROBE, INVALID_TEMPLATE, COMPANION_GENERATOR, FB06_LEDGER,
             PLAN_INPUTS["nested-assumption-probe"],
             ROOT / "lakefile.toml", ROOT / "lean-toolchain",
             ROOT / "packages/mathlib/lakefile.toml",
             ROOT / "packages/verso/lakefile.toml",
             ROOT / "tests/corpus/projects/analysisdefs/lakefile.toml"}
    queue = [ROOT / row["corpusPath"] for row in fixture_rows()]
    manifest = json.loads(MANIFEST.read_text())
    queue.extend(ROOT / row["corpusPath"] for row in manifest["sourceFiles"]
                 if row.get("repository") == "analysisdefs" and row.get("relativeSource") == "examples/CKN.lean")
    for module in ("LeanPrint.Bridge.Legacy", "LeanPrint.Core.Plan",
                   "LeanPrint.Core.Decode", "LeanPrint.Core.Validate",
                   "LeanPrintVerso.RenderTeX"):
        source = build_harness.source_for(module)
        if source:
            queue.append(source)
    while queue:
        path = queue.pop()
        if path in files or not path.is_file():
            continue
        files.add(path)
        for module in build_harness.imports(path):
            source = build_harness.source_for(module)
            if source and source not in files:
                queue.append(source)
    result = hashlib.sha256()
    for path in sorted(files):
        if path.is_file():
            result.update(str(path.relative_to(ROOT)).encode() + b"\0" + path.read_bytes() + b"\0")
    return result.hexdigest()


def fixture_rows() -> list[dict]:
    manifest = json.loads(MANIFEST.read_text())
    return sorted((row for row in manifest["testFiles"]
                   if row["repository"] == "analysisdefs" and row["relativeSource"].startswith("tests/")
                   and row["relativeSource"].endswith(".lean")), key=lambda row: row["relativeSource"])


def run(command: list[str], *, timeout: int, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
    return subprocess.run(command, cwd=ROOT, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout)


def classify_failure(output: str) -> str:
    missing = ("Missing source/dependency module", "Incompatible toolchain", "No such file or directory",
               "Selected model is at capacity")
    return "blocked" if any(token in output for token in missing) else "fail"


def run_lean_fixture(row: dict, timeout: int) -> dict:
    source = ROOT / row["corpusPath"]
    if not source.is_file() or digest(source) != row["sha256"]:
        return {"fixture": row["relativeSource"], "status": "fail", "detail": "Copied fixture hash mismatch"}
    generated = FRESH_OUTPUTS.get(source.name)
    if generated:
        generated.parent.mkdir(parents=True, exist_ok=True)
    prior = generated.stat().st_mtime_ns if generated and generated.is_file() else None
    command = [sys.executable, str(ROOT / "scripts/build.py"), str(source)]
    started = time.monotonic()
    try:
        process = run(command, timeout=timeout)
        output = process.stdout
        status = "pass" if process.returncode == 0 else classify_failure(output)
        detail = f"exit {process.returncode}"
    except subprocess.TimeoutExpired as exc:
        output = (exc.stdout or b"")
        if isinstance(output, bytes):
            output = output.decode(errors="replace")
        status, detail = "fail", f"timed out after {timeout}s"
    log = OUTPUT / "corpus-lean" / (source.stem + ".log")
    log.parent.mkdir(parents=True, exist_ok=True)
    log.write_text(output, encoding="utf-8")
    fresh = bool(generated and generated.is_file() and
                 (prior is None or generated.stat().st_mtime_ns > prior))
    if status == "pass" and generated:
        if not fresh:
            status, detail = "fail", f"export was not refreshed: {generated.relative_to(ROOT)}"
    return {"fixture": row["relativeSource"], "status": status, "detail": detail,
            "seconds": round(time.monotonic() - started, 3), "log": str(log.relative_to(ROOT)),
            "output": str(generated.relative_to(ROOT)) if generated and generated.is_file() else None,
            "freshOutput": fresh}


EXPECTED_OLD_DIAGNOSTICS = {
    "AnalysisPresentationRepairs.lean": ["Expected is integrable on }\\mathbb R^{3}",
                                          "Expected is integrable on }\\mathbb R^{3}",
                                          "Expected \\mathbb R\\times",
                                          "Expected has finite support", "Expected otherwise"],
    "AnalysisRelations.lean": ["Expected derivative }v",
                                "Expected uniformly on }\\mathbb R^{3}",
                                "Expected (-\\infty,1)"],
    "BasicStructures.lean": ["Expected \\text{a proposition}", "Application type mismatch",
                              "elaboration function for `Mathlib.Tactic.superscriptTerm`", "Expected C_b"],
    "ClassicalAnalysis.lean": ["Expected \\int_{2}^{1}", "Expected [\\min(2,1),\\max(2,1)]"],
    "ExplicitTypes.lean": ["Expected 0_{(\\mathbb{N})}", "Expected \\mapsto n",
                            "Expected \\mapsto x + 1"],
    "FiniteAverages.lean": ["Expected i\\in [7]", "Expected \\PrintAverageSum_{j\\in [3^{k}]^{d}}\\,",
                             "Expected \\sum_{j\\in [7]^{2}}\\,", "Expected \\PrintAverageSum_{j\\in [0]^{0}}"],
    "FormulaGrouping.lean": ["Expected [0,1)", "Expected [0,1]"],
    "LinearConstructions.lean": ["Expected 1,2,3",
                                 "Expected \\operatorname{inv}_{\\mathrm{or}\\,0}(0_"],
    "NaturalPresentation.lean": ["Missing such that", "Missing such that the following hold"],
    "QuantifiedBounds.lean": ["Assumption consumer was not given its scoped condition",
                              "Nested quantified assumption lost its canonical tree"],
    "Records.lean": ["Expected PrintUnsupported"],
    "ReusableNotation.lean": ["Expected i\\in [2]", "Expected j\\in [3]"],
    "Renderer.lean": ["Expected 2\\,e_{0}", "Expected [N]", "Expected [0]", "Expected [N + 1]",
                      "Expected 2 \\cdot 3 + 7", "Expected \\mapsto X",
                      "Expected \\PrintUnsupported", "Expected \\PrintUnsupported"],
    "SpaceHierarchy.lean": ["Type mismatch", "(kernel) declaration has metavariables",
                             "Failed to find LCNF signature", "elaboration function for", "elaboration function for"],
    "TemplateGrouping.lean": ["Expected \\exp(x \\cdot y)"],
}


def run_companion(row: dict, timeout: int) -> dict:
    """Compile a hash-pinned policy/API companion after its original was run."""
    if str(ROOT) not in sys.path:
        sys.path.insert(0, str(ROOT))
    from tests.corpus.adaptations.generate import PINS, generate

    name = row["relativeSource"]
    if name not in PINS:
        return {"fixture": name, "status": "blocked", "detail": "No reviewed companion"}
    try:
        source = generate(name)
    except (OSError, ValueError) as error:
        return {"fixture": name, "status": "fail", "detail": f"Companion generation rejected: {error}"}
    started = time.monotonic()
    try:
        process = run([sys.executable, str(ROOT / "scripts/build.py"), str(source)], timeout=timeout)
        output = process.stdout
        status = "pass" if process.returncode == 0 else classify_failure(output)
        detail = f"exit {process.returncode}"
    except subprocess.TimeoutExpired as exc:
        output = exc.stdout or b""
        if isinstance(output, bytes):
            output = output.decode(errors="replace")
        status, detail = "fail", f"timed out after {timeout}s"
    log = OUTPUT / "corpus-companion" / (source.stem + ".log")
    log.parent.mkdir(parents=True, exist_ok=True)
    log.write_text(output)
    return {"fixture": name, "status": status, "detail": detail,
            "seconds": round(time.monotonic() - started, 3),
            "source": str(source.relative_to(ROOT)), "log": str(log.relative_to(ROOT))}


def classify_approved_original(original: dict, companion: dict) -> bool:
    """Only the complete observed historical diagnostic set can be superseded."""
    if original["status"] != "fail" or companion["status"] != "pass":
        return False
    expected = EXPECTED_OLD_DIAGNOSTICS.get(Path(original["fixture"]).name)
    if expected is None:
        return False
    output = (ROOT / original["log"]).read_text()
    actual = [line.split("error:", 1)[1].strip() for line in output.splitlines()
              if ": error:" in line]
    return len(actual) == len(expected) and all(
        found.startswith(allowed) for found, allowed in zip(actual, expected))


def run_ckn_example(timeout: int) -> dict:
    manifest = json.loads(MANIFEST.read_text())
    row = next((row for row in manifest["sourceFiles"]
                if row.get("repository") == "analysisdefs" and row.get("relativeSource") == "examples/CKN.lean"), None)
    if row is None:
        return {"status": "blocked", "detail": "Missing CKN source fixture in manifest"}
    source = ROOT / row["corpusPath"]
    if not source.is_file() or digest(source) != row["sha256"]:
        return {"status": "fail", "detail": "CKN source fixture hash mismatch"}
    targets = {name: PLAN_INPUTS[name] for name in ("ckn-expressions", "ckn-reference")}
    for path in targets.values():
        path.parent.mkdir(parents=True, exist_ok=True)
    prior = {name: path.stat().st_mtime_ns if path.is_file() else None for name, path in targets.items()}
    command = [sys.executable, str(ROOT / "scripts/build.py"), str(source)]
    started = time.monotonic()
    try:
        process = run(command, timeout=timeout)
        output = process.stdout
        status = "pass" if process.returncode == 0 else classify_failure(output)
        detail = f"exit {process.returncode}"
    except subprocess.TimeoutExpired as exc:
        output = exc.stdout or b""
        if isinstance(output, bytes):
            output = output.decode(errors="replace")
        status, detail = "fail", f"timed out after {timeout}s"
    log = OUTPUT / "corpus-lean/CKN-example.log"
    log.parent.mkdir(parents=True, exist_ok=True)
    log.write_text(output)
    fresh = {name: path.is_file() and (prior[name] is None or path.stat().st_mtime_ns > prior[name])
             for name, path in targets.items()}
    if status == "pass" and not all(fresh.values()):
        status, detail = "fail", "CKN example did not freshly export both pretty and reference JSON"
    return {"status": status, "detail": detail, "seconds": round(time.monotonic() - started, 3),
            "log": str(log.relative_to(ROOT)), "freshOutputs": fresh}


def run_heldout_example(timeout: int) -> dict:
    """Refresh the native layout seed under the same compiler checkpoint."""
    source = ROOT / "tests/HeldOut.lean"
    target = OUTPUT / "heldout-plan.json"
    prior = target.stat().st_mtime_ns if target.is_file() else None
    started = time.monotonic()
    try:
        process = run([sys.executable, str(ROOT / "scripts/build.py"), str(source)],
                      timeout=timeout)
        output = process.stdout
        status = "pass" if process.returncode == 0 else classify_failure(output)
        detail = f"exit {process.returncode}"
    except subprocess.TimeoutExpired as exc:
        output = exc.stdout or b""
        if isinstance(output, bytes):
            output = output.decode(errors="replace")
        status, detail = "fail", f"timed out after {timeout}s"
    log = OUTPUT / "corpus-lean/HeldOut.log"
    log.parent.mkdir(parents=True, exist_ok=True)
    log.write_text(output)
    fresh = target.is_file() and (prior is None or target.stat().st_mtime_ns > prior)
    if status == "pass" and not fresh:
        status, detail = "fail", "HeldOut source did not freshly export the native layout seed"
    return {"status": status, "detail": detail, "seconds": round(time.monotonic() - started, 3),
            "log": str(log.relative_to(ROOT)), "freshOutput": fresh}


def bridge_plans(timeout: int, ready: dict[str, bool]) -> list[dict]:
    rows = []
    prerequisite = run([sys.executable, str(ROOT / "scripts/build.py"),
                        "LeanPrint.Bridge.Legacy", "LeanPrint.Core.Plan"], timeout=timeout)
    if prerequisite.returncode:
        status = classify_failure(prerequisite.stdout)
        return [{"fixture": name, "status": status, "detail": "New bridge/plan compilation failed",
                 "logTail": prerequisite.stdout[-3000:]} for name in PLAN_INPUTS]
    environment = run([sys.executable, str(ROOT / "scripts/build.py"), "--env"], timeout=timeout)
    if environment.returncode:
        return [{"fixture": name, "status": "blocked", "detail": "Cannot resolve new Lean environment"}
                for name in PLAN_INPUTS]
    env = os.environ.copy()
    env.update(json.loads(environment.stdout))
    with tempfile.TemporaryDirectory(prefix="leanprint-corpus-bridge-") as scratch:
        bridge = Path(scratch) / "CorpusBridge.lean"
        bridge.write_text(BRIDGE_MAIN)
        for name, source in PLAN_INPUTS.items():
            if not ready.get(name):
                rows.append({"fixture": name, "status": "blocked", "detail": "Fresh new-compiler export unavailable"})
                continue
            if not source.is_file():
                rows.append({"fixture": name, "status": "blocked", "detail": f"Missing {source}"})
                continue
            try:
                result = run(["lean", "--run", str(bridge), str(source)],
                             timeout=timeout, env=env)
                if result.returncode:
                    rows.append({"fixture": name, "status": "fail",
                                 "detail": f"Bridge returned {result.returncode}: {result.stdout[-3000:]}"})
                    continue
                plan = json.loads(result.stdout)
                if plan.get("schema") != 3:
                    rows.append({"fixture": name, "status": "fail", "detail": "Bridge did not emit schema 3"})
                    continue
                target = OUTPUT / "corpus-plan" / (name + ".json")
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(json.dumps(plan, ensure_ascii=False, indent=2) + "\n")
                if str(ROOT / "python") not in sys.path:
                    sys.path.insert(0, str(ROOT / "python"))
                from leanprint.render_tex import declarations_of
                rows.append({"fixture": name, "status": "pass", "declarations": len(declarations_of(plan)),
                             "output": str(target.relative_to(ROOT))})
            except (subprocess.TimeoutExpired, ValueError) as exc:
                rows.append({"fixture": name, "status": "fail", "detail": str(exc)})
    return rows


def plan_probe(timeout: int) -> dict:
    target = OUTPUT / "corpus-plan/plan-probe.json"
    previous = target.stat().st_mtime_ns if target.is_file() else None
    prerequisite = run([sys.executable, str(ROOT / "scripts/build.py"), "LeanPrint.Core.Plan"], timeout=timeout)
    if prerequisite.returncode:
        return {"status": classify_failure(prerequisite.stdout), "detail": "New Core.Plan compilation failed",
                "logTail": prerequisite.stdout[-3000:]}
    environment = run([sys.executable, str(ROOT / "scripts/build.py"), "--env"], timeout=timeout)
    if environment.returncode:
        return {"status": "blocked", "detail": "Cannot resolve new Lean environment"}
    env = os.environ.copy()
    env.update(json.loads(environment.stdout))
    target.parent.mkdir(parents=True, exist_ok=True)
    result = run(["lean", "--run", str(PLAN_PROBE), str(target)], timeout=timeout, env=env)
    log = OUTPUT / "corpus-lean/PlanProbe.log"
    log.parent.mkdir(parents=True, exist_ok=True)
    log.write_text(result.stdout)
    fresh = target.is_file() and (previous is None or target.stat().st_mtime_ns > previous)
    status = "pass" if result.returncode == 0 and fresh else "fail"
    return {"status": status, "detail": f"exit {result.returncode}; fresh={fresh}",
            "log": str(log.relative_to(ROOT)), "output": str(target.relative_to(ROOT)) if fresh else None}


def invalid_template_probe(timeout: int) -> dict:
    """Require a real new-compiler rejection before invalid math is published."""
    target = OUTPUT / "invalid-template-should-not-exist.json"
    target.unlink(missing_ok=True)
    log = OUTPUT / "corpus-lean/InvalidTemplate.log"
    log.parent.mkdir(parents=True, exist_ok=True)
    try:
        result = run([sys.executable, str(ROOT / "scripts/build.py"), str(INVALID_TEMPLATE)],
                     timeout=timeout)
        output = result.stdout
        rejected = result.returncode != 0 and "unresolved notation template" in output.casefold()
        status = "pass" if rejected and not target.exists() else "fail"
        detail = f"exit {result.returncode}; unresolved-template diagnostic={rejected}; published={target.exists()}"
    except subprocess.TimeoutExpired as exc:
        output = exc.stdout or b""
        if isinstance(output, bytes):
            output = output.decode(errors="replace")
        status, detail = "fail", f"timed out after {timeout}s"
    log.write_text(output)
    return {"status": status, "detail": detail, "log": str(log.relative_to(ROOT))}


def python_port(timeout: int, selector: str) -> dict:
    command = [sys.executable, "-m", "unittest", "discover", "-s", "tests",
               "-p", "test_legacy_behaviors.py", "-k", selector, "-v"]
    try:
        result = run(command, timeout=timeout)
        status = "pass" if result.returncode == 0 else "fail"
        output = result.stdout
        detail = f"exit {result.returncode}"
    except subprocess.TimeoutExpired as exc:
        status, detail = "fail", f"timed out after {timeout}s"
        output = (exc.stdout or b"")
        if isinstance(output, bytes):
            output = output.decode(errors="replace")
    log = OUTPUT / f"corpus-python-{selector}.log"
    log.parent.mkdir(parents=True, exist_ok=True)
    log.write_text(output)
    return {"status": status, "detail": detail, "log": str(log.relative_to(ROOT))}


def native_unittest_port(timeout: int, seed_fresh: bool, filename: str,
                         module: str, expected_count: int, log_name: str) -> dict:
    """Run a strict native TeX/PDF suite with a fresh held-out plan."""
    source = ROOT / "tests" / filename
    seed = OUTPUT / "heldout-plan.json"
    if not source.is_file() or not seed.is_file() or not seed_fresh:
        return {"status": "blocked", "detail": "Native test or fresh schema-3 held-out seed unavailable"}
    prerequisite = run([sys.executable, str(ROOT / "scripts/build.py"),
                        str(ROOT / "packages/verso/Main.lean")], timeout=timeout)
    if prerequisite.returncode:
        return {"status": classify_failure(prerequisite.stdout),
                "detail": "Native Verso renderer compilation failed",
                "logTail": prerequisite.stdout[-3000:]}
    environment = run([sys.executable, str(ROOT / "scripts/build.py"), "--env"], timeout=timeout)
    if environment.returncode:
        return {"status": "blocked", "detail": "Cannot resolve native Lean environment"}
    env = os.environ.copy()
    env.update(json.loads(environment.stdout))
    env = with_optional_tex_runtime(env, ROOT)
    env["LEANPRINT_NATIVE_COMMAND"] = json.dumps(
        ["lean", "--run", str(ROOT / "packages/verso/Main.lean")])
    env.pop("LEANPRINT_LAYOUT_ORACLE", None)
    command = [sys.executable, "-m", "unittest", "-v", module]
    try:
        result = run(command, timeout=timeout, env=env)
        output = result.stdout
        ran = re.search(r"Ran (\d+) tests? in", output)
        count = int(ran.group(1)) if ran else 0
        status = "pass" if (result.returncode == 0 and count == expected_count and
                            "skipped=" not in output and "expected failures=" not in output) else (
            "blocked" if count == 0 and "BLOCKED:" in output else "fail")
        detail = f"exit {result.returncode}; native tests run={count}/{expected_count}"
    except subprocess.TimeoutExpired as exc:
        output = exc.stdout or b""
        if isinstance(output, bytes):
            output = output.decode(errors="replace")
        status, detail = "fail", f"timed out after {timeout}s"
    log = OUTPUT / log_name
    log.parent.mkdir(parents=True, exist_ok=True)
    log.write_text(output)
    return {"status": status, "detail": detail, "log": str(log.relative_to(ROOT))}


def python_layout_port(timeout: int, seed_fresh: bool) -> dict:
    """Exercise all 25 frozen layout ports through the production native CLI."""
    return native_unittest_port(timeout, seed_fresh, "test_legacy_layout.py",
                                "tests.test_legacy_layout.LegacyLayoutPorts", 25,
                                "corpus-python-native-layout.log")


def native_pagination_port(timeout: int, seed_fresh: bool) -> dict:
    """Exercise all five measured pagination and overflow regressions."""
    return native_unittest_port(timeout, seed_fresh, "test_native_pagination.py",
                                "tests.test_native_pagination.NativePaginationTests", 5,
                                "corpus-python-native-pagination.log")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list", action="store_true", help="list fixtures without building")
    parser.add_argument("--timeout", type=int, default=900, help="per-fixture timeout in seconds")
    parser.add_argument("--only", action="append", help="run only a named Lean fixture; repeatable")
    parser.add_argument("--skip-lean", action="store_true", help="run bridge/Python port only")
    parser.add_argument("--skip-python", action="store_true", help="run Lean fixtures only")
    parser.add_argument("--report", type=Path, default=OUTPUT / "corpus-results.json")
    args = parser.parse_args()
    fixtures = fixture_rows()
    if args.only:
        wanted = set(args.only)
        fixtures = [row for row in fixtures if Path(row["relativeSource"]).stem in wanted]
        unknown = wanted - {Path(row["relativeSource"]).stem for row in fixtures}
        if unknown:
            parser.error("Unknown fixture(s): " + ", ".join(sorted(unknown)))
    if args.list:
        for row in fixtures:
            print(f'{row["relativeSource"]}: {row.get("assertionCount", 0)} explicit markers')
        print(f"{len(fixtures)} exact copied Lean fixtures")
        return 0
    if not args.only and len(fixtures) != 35:
        parser.error(f"Expected all 35 copied Lean fixtures; found {len(fixtures)}")
    result = {"schema": 1, "capturedAtUtc": datetime.now(timezone.utc).isoformat(),
              "leanFixtures": [], "companions": [], "cknExample": None, "heldoutExample": None,
              "bridgePlans": [], "planProbe": None,
              "invalidTemplate": None, "pythonPort": None, "pythonSource": None,
              "pythonImplications": None, "pythonSecurity": None, "pythonLayout": None,
              "nativePagination": None,
              "compilerSourceStartSha256": compiler_fingerprint(),
              "typescriptHostTests": {"status": "not-run", "count": 65,
                  "reason": "Original TypeScript tests import the separate LiveVerso host application; web-renderer ports require their own adapter."}}
    interrupted = False
    try:
        if not args.skip_lean:
            for row in fixtures:
                item = run_lean_fixture(row, args.timeout)
                result["leanFixtures"].append(item)
                print(f'{item["status"].upper():7} {item["fixture"]}: {item["detail"]}', flush=True)
            for row, original in zip(fixtures, result["leanFixtures"]):
                if Path(row["relativeSource"]).name not in EXPECTED_OLD_DIAGNOSTICS:
                    continue
                companion = run_companion(row, args.timeout)
                result["companions"].append(companion)
                print(f'{companion["status"].upper():7} companion {companion["fixture"]}: {companion["detail"]}', flush=True)
                if classify_approved_original(original, companion):
                    original["originalStatus"] = "fail"
                    original["status"] = "superseded"
                    original["detail"] = "Exact reviewed historical diagnostics; pinned companion passed"
            result["cknExample"] = run_ckn_example(args.timeout)
            print(f'{result["cknExample"]["status"].upper():7} examples/CKN.lean: {result["cknExample"]["detail"]}', flush=True)
            result["heldoutExample"] = run_heldout_example(args.timeout)
            print(f'{result["heldoutExample"]["status"].upper():7} tests/HeldOut.lean: {result["heldoutExample"]["detail"]}', flush=True)
            result["invalidTemplate"] = invalid_template_probe(args.timeout)
            print(f'{result["invalidTemplate"]["status"].upper():7} InvalidTemplate.lean: {result["invalidTemplate"]["detail"]}', flush=True)
        if not args.skip_python:
            result["planProbe"] = plan_probe(args.timeout)
            print(f'{result["planProbe"]["status"].upper():7} PlanProbe.lean: {result["planProbe"]["detail"]}', flush=True)
            fresh_files = {row["fixture"]: row.get("freshOutput", False) for row in result["leanFixtures"]}
            fresh_ckn = result["cknExample"].get("freshOutputs", {}) if result["cknExample"] else {}
            ready = {
                "renderer-tests": args.skip_lean or fresh_files.get("tests/Renderer.lean", False),
                "reference-tests": args.skip_lean or fresh_files.get("tests/Reference.lean", False),
                "ckn-expressions": args.skip_lean or fresh_ckn.get("ckn-expressions", False),
                "ckn-reference": args.skip_lean or fresh_ckn.get("ckn-reference", False),
                "nested-assumption-probe": True,
            }
            result["bridgePlans"] = bridge_plans(args.timeout, ready)
            if all(row["status"] == "pass" for row in result["bridgePlans"]) and result["planProbe"]["status"] == "pass":
                result["pythonPort"] = python_port(args.timeout, "LegacyBehaviorPorts")
            else:
                result["pythonPort"] = {"status": "blocked", "detail": "Schema-3 bridge plans or Core probe unavailable"}
            result["pythonSource"] = python_port(args.timeout, "SourceProvenancePorts")
            result["pythonImplications"] = python_port(args.timeout, "ImplicationAdapterPorts")
            result["pythonSecurity"] = python_port(args.timeout, "SecurityAdapterPorts")
            result["pythonLayout"] = python_layout_port(
                args.timeout, bool(result["heldoutExample"] and result["heldoutExample"].get("freshOutput")))
            result["nativePagination"] = native_pagination_port(
                args.timeout, bool(result["heldoutExample"] and result["heldoutExample"].get("freshOutput")))
    except KeyboardInterrupt:
        interrupted = True
        result["interrupted"] = True
    rows = [*result["leanFixtures"], *result["companions"], *result["bridgePlans"]]
    if result["cknExample"]:
        rows.append(result["cknExample"])
    if result["heldoutExample"]:
        rows.append(result["heldoutExample"])
    if result["invalidTemplate"]:
        rows.append(result["invalidTemplate"])
    if result["planProbe"]:
        rows.append(result["planProbe"])
    if result["pythonPort"]:
        rows.append(result["pythonPort"])
    if result["pythonSource"]:
        rows.append(result["pythonSource"])
    if result["pythonImplications"]:
        rows.append(result["pythonImplications"])
    if result["pythonSecurity"]:
        rows.append(result["pythonSecurity"])
    if result["pythonLayout"]:
        rows.append(result["pythonLayout"])
    if result["nativePagination"]:
        rows.append(result["nativePagination"])
    counts = {status: sum(row["status"] == status for row in rows)
              for status in ("pass", "fail", "blocked", "superseded")}
    full_scope = not args.only and not args.skip_lean and not args.skip_python
    if not full_scope or interrupted:
        counts["blocked"] += 1
        result["scope"] = "partial: interrupted or full 35-fixture, fresh HeldOut, invalid-template, five-bridge/Python and native-layout gate was not requested"
    else:
        result["scope"] = "all 35 original Lean fixtures and hash-pinned companions, CKN and HeldOut examples, invalid-template rejection, five bridge plans, Python ports, native layout and pagination suites"
    result["compilerSourceEndSha256"] = compiler_fingerprint()
    if result["compilerSourceStartSha256"] != result["compilerSourceEndSha256"]:
        counts["fail"] += 1
        result["compilerSourceStability"] = "fail: source changed during the sequential run"
    else:
        result["compilerSourceStability"] = "pass: identical source bytes before and after run"
    result["counts"] = counts
    result["status"] = "fail" if counts["fail"] else "blocked" if counts["blocked"] else "pass"
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps({"status": result["status"], "counts": counts, "report": str(args.report)}, indent=2))
    return 1 if result["status"] == "fail" else 2 if result["status"] == "blocked" else 0


if __name__ == "__main__":
    sys.exit(main())
