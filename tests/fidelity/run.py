#!/usr/bin/env python3
"""A12: kernel-compare pinned CKN statements and historical target declarations.

This runner reads independent, hashed source snapshots. It generates temporary
Lean files and invokes the pinned toolchain against existing dependency builds;
it does not edit the source projects or infer fidelity from rendered text.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "scripts"))
from build import environment as lean_environment  # noqa: E402
import migration_sources  # noqa: E402

CHALLENGE = HERE / "inputs/Challenge.lean.source"
CHALLENGE_SHA256 = "7cf586519768cacc3492a4ed1f13a6a79559b0a48a5565567d67ba870606522a"
BASELINE = ROOT / "tests/corpus/analysisdefs/tests/targets-baseline.json"
BASELINE_SHA256 = "907f4af394d60e867da76c8ba7be4ab6bfe2d4dee84fa7c1d15e523153fbea17"
ANNOTATED = ROOT / "tests/corpus/analysisdefs/examples/CKN.lean"
KERNEL = HERE / "Kernel.lean"
EXPECTED_CKN = (
    "epsilonRegularityL3", "epsilonRegularityGradient", "caffarelliKohnNirenberg",
)
EXCLUDED = {
    "AnalysisDefsTargets.KdV.h1Norm": "replaced by the intrinsic library H¹ norm",
    "AnalysisDefsTargets.KdV.HasH1Regularity": "continuity now uses the intrinsic H¹ norm",
    "AnalysisDefsTargets.KdV.IsMultiSolitonAt": "asymptotics now use the intrinsic H¹ norm",
    "AnalysisDefsTargets.KdV.nonDispersiveSchwartzSolutionsAreMultiSolitons":
        "initial data use SchwartzFunctions membership instead of a bundled SchwartzMap",
}
THEOREM = re.compile(r"^theorem (\w+)(.*?) :=\s*by\s+sorry\b", re.M | re.S)
DECLARATION = re.compile(r"^(?:private |noncomputable )?(?:def|abbrev|structure)\s+(\w+)", re.M)
REPORT_MARKER = re.compile(r"FIDELITY_JSON:(\{[^\n]+\})")


def verified_bytes(path: Path, digest: str) -> bytes:
    content = path.read_bytes()
    actual = hashlib.sha256(content).hexdigest()
    if actual != digest:
        raise ValueError(f"Independent baseline digest changed for {path}: expected {digest}, got {actual}")
    return content


def kernel_source() -> str:
    source = KERNEL.read_text()
    if not source.startswith("import Lean\n"):
        raise ValueError("Kernel helper lost its standalone Lean import")
    return source.removeprefix("import Lean\n")


def ckn_source() -> tuple[str, dict]:
    reference = verified_bytes(CHALLENGE, CHALLENGE_SHA256).decode("utf-8")
    signatures = THEOREM.findall(reference)
    names = tuple(name for name, _ in signatures)
    if names != EXPECTED_CKN:
        raise ValueError(f"Pinned comparator theorem set changed: {names}")
    annotated = ANNOTATED.read_text()
    closing = re.search(r"^end CKNChallenge\s*$", annotated, re.M)
    if closing is None:
        raise ValueError("Annotated CKN source lost its namespace closing boundary")
    prelude = annotated[:closing.start()]
    declarations = "\n".join(f"axiom reference_{name}{signature}" for name, signature in signatures)
    pairs = ", ".join(
        f"(`CKNChallenge.{name}, `CKNChallenge.reference_{name})" for name in names
    )
    command = (
        "open Lean Meta Elab Command\n"
        "run_elab do\n"
        f"  let report ← LeanPrintFidelity.checkStatementTypes #[{pairs}]\n"
        '  logInfo m!"FIDELITY_JSON:{report.compress}"\n'
    )
    source = (
        "import Lean\n" + prelude + "\n" + declarations + "\nend CKNChallenge\n\n"
        + kernel_source() + "\n" + command
    )
    return source, {
        "referenceSha256": CHALLENGE_SHA256,
        "annotatedSha256": hashlib.sha256(annotated.encode()).hexdigest(),
        "theorems": list(names), "proofBodiesCompared": False,
    }


def target_source() -> tuple[str, dict]:
    baseline = json.loads(verified_bytes(BASELINE, BASELINE_SHA256))
    if set(baseline) != {
        "AnalysisDefsTargets/CKN.lean", "AnalysisDefsTargets/Heat.lean",
        "AnalysisDefsTargets/KdV.lean",
    }:
        raise ValueError("Historical target baseline file set changed")
    snapshots: list[str] = []
    names: list[str] = []
    for path, original in baseline.items():
        code = re.sub(r"^(?:(?:public|meta)\s+)?import .*\n", "", original, flags=re.M)
        match = re.search(r"^namespace (\S+)", code, re.M)
        if match is None:
            raise ValueError(f"Historical target {path} has no namespace")
        namespace = match.group(1)
        names.extend(f"{namespace}.{name}" for name in DECLARATION.findall(code))
        # Keep the historical declarations intact. The outer section closes
        # any noncomputable section after the source's own namespace closing.
        section_closings = "end\n" * len(re.findall(r"^noncomputable section\s*$", code, re.M))
        snapshots.append(
            "section\nnamespace FidelitySnapshot\n" + code + "\n" +
            section_closings + "end FidelitySnapshot\nend\n"
        )
    if len(names) != 23 or set(EXCLUDED) - set(names):
        raise ValueError(f"Historical target selection changed: {len(names)} declarations")
    checked = [name for name in names if name not in EXCLUDED]
    if len(checked) != 19:
        raise ValueError("Target comparison must exclude exactly four changed KdV APIs")
    selected_names = ", ".join("`" + name for name in checked)
    excluded_names = ", ".join("`" + name for name in EXCLUDED)
    command = (
        "open Lean Meta Elab Command\n"
        "run_elab do\n"
        f"  let report ← LeanPrintFidelity.check #[{selected_names}] #[{excluded_names}]\n"
        '  logInfo m!"FIDELITY_JSON:{report.compress}"\n'
    )
    source = (
        "import AnalysisDefsTargets.CKN\nimport AnalysisDefsTargets.Heat\n"
        "import AnalysisDefsTargets.KdV\nimport Lean\n\n" + "\n".join(snapshots) +
        "\n" + kernel_source() + "\n" + command
    )
    current_root = ROOT / "tests/corpus/projects/analysisdefs"
    current_hashes = {}
    compiled_source_hashes = {}
    for path in baseline:
        frozen = (current_root / path).read_bytes()
        module = path.removesuffix(".lean").replace("/", ".")
        generated, _, _ = migration_sources.transform(module, frozen)
        overlay = migration_sources.OUTPUT_ROOT / path
        if not overlay.is_file() or overlay.read_bytes() != generated:
            raise ValueError(f"Compiled target source overlay is missing or stale: {overlay}")
        current_hashes[path] = hashlib.sha256(frozen).hexdigest()
        compiled_source_hashes[path] = hashlib.sha256(generated).hexdigest()
    return source, {
        "baselineSha256": BASELINE_SHA256,
        "baselineFiles": list(baseline),
        "currentSourceSha256": current_hashes,
        "compiledSourceSha256": compiled_source_hashes,
        "selectedDeclarations": checked,
        "excludedApiChanges": EXCLUDED,
    }


def run_case(label: str, source: str, inputs: dict) -> dict:
    started = time.monotonic()
    modules = ("Math",) if label == "ckn" else (
        "AnalysisDefsTargets.CKN", "AnalysisDefsTargets.Heat", "AnalysisDefsTargets.KdV",
    )
    artifact_hashes = {}
    for module in modules:
        imported_artifact = ROOT / ".local/build/lib/lean" / Path(*module.split(".")).with_suffix(".olean")
        if not imported_artifact.is_file():
            raise OSError(f"Required compiled import is absent: {imported_artifact}")
        artifact_hashes[module] = hashlib.sha256(imported_artifact.read_bytes()).hexdigest()
    inputs = {**inputs, "compiledImportSha256": artifact_hashes}
    with tempfile.TemporaryDirectory(prefix=f"leanprint-fidelity-{label}-") as scratch:
        source_file = Path(scratch) / f"{label}.lean"
        source_file.write_text(source)
        result = subprocess.run(
            ["lean", str(source_file)], cwd=ROOT, env=lean_environment(),
            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
    output = result.stdout
    markers = REPORT_MARKER.findall(output)
    if result.returncode == 0 and "PANIC" not in output and len(markers) == 1:
        kernel = json.loads(markers[0])
        if kernel.get("status") == "pass" and kernel.get("negativeControlRejected") is True:
            return {
                "status": "pass", "seconds": time.monotonic() - started,
                "generatedSourceSha256": hashlib.sha256(source.encode()).hexdigest(),
                "inputs": inputs, "kernel": kernel,
            }
    return {
        "status": "fail", "seconds": time.monotonic() - started,
        "generatedSourceSha256": hashlib.sha256(source.encode()).hexdigest(),
        "inputs": inputs, "exitCode": result.returncode, "compilerOutput": output,
        "markerCount": len(markers),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", choices=("ckn", "targets"))
    parser.add_argument("--report", type=Path, default=ROOT / "output/acceptance/fidelity.json")
    options = parser.parse_args()
    report = {
        "contract": "A12-kernel-fidelity-v1",
        "toolchain": (ROOT / "lean-toolchain").read_text().strip(),
        "scope": options.only or "all",
        "cases": {},
    }
    try:
        for label, build_source in (("ckn", ckn_source), ("targets", target_source)):
            if options.only and options.only != label:
                continue
            source, inputs = build_source()
            report["cases"][label] = run_case(label, source, inputs)
            print(f"{label}: {report['cases'][label]['status']}", flush=True)
    except (OSError, ValueError, RuntimeError) as error:
        report["setupError"] = str(error)
        print(f"Fidelity setup failed: {error}", file=sys.stderr)
    cases_pass = bool(report["cases"]) and all(
        item["status"] == "pass" for item in report["cases"].values()
    ) and "setupError" not in report
    report["status"] = ("partial" if options.only else "pass") if cases_pass else "fail"
    options.report.parent.mkdir(parents=True, exist_ok=True)
    options.report.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n")
    print(f"report: {options.report}")
    return 0 if cases_pass else 1


if __name__ == "__main__":
    raise SystemExit(main())
