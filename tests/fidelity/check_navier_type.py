#!/usr/bin/env python3
"""Kernel-check the one historical/current Navier Lean-type text delta.

The two exact JSON strings are pinned, restored only where standalone pretty
text loses authored type context, and elaborated as independent axiom types.
The shared kernel helper compares both to the actual compiled theorem, so
string normalization alone cannot authorize the acceptance exception.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import tempfile

from run import ROOT, kernel_source, lean_environment, REPORT_MARKER

OLD = ROOT / "tests/corpus/expected/navier-stokes.presentation.json"
NEW = ROOT / "output/targets/navier-stokes/legacy.json"
IMPORT = ROOT / ".local/build/lib/lean/AnalysisDefsTargets/NavierStokes.olean"
KERNEL = ROOT / "tests/fidelity/Kernel.lean"
NAME = "NavierStokes.GenericTupleRealization.exists_realization"
INDEX = 246
OLD_TYPE_SHA256 = "5d50c9204b2d1d963881494881d757a6a44daf338dd076978bec3f2b6a269b29"
NEW_TYPE_SHA256 = "315952e900d18b4109050dbf6ee33bca4ebe2b8280d28b98607eaeacd39f5203"
PARSE_REPAIRS = (
    ("(↑⊤)", "∞", 6),
    ("↑k", "(k : ℝ)", 1),
    ("↑(a j)", "(a j : ℝ)", 2),
)


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def inputs() -> tuple[str, str]:
    expected = json.loads(OLD.read_text())["entries"][INDEX]
    spec = importlib.util.spec_from_file_location("acceptance_reader", ROOT / "tests/support/acceptance.py")
    if spec is None or spec.loader is None:
        raise RuntimeError("Could not load streamed JSON reader")
    reader = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reader)
    actual = next((entry for index, entry in enumerate(reader.iter_json_array(NEW, "declarations"))
                   if index == INDEX), None)
    if actual is None or expected["name"] != NAME or actual["name"] != NAME:
        raise ValueError("Navier theorem position or declaration identity changed")
    old, new = expected["leanType"], actual["leanType"]
    if sha(old.encode()) != OLD_TYPE_SHA256 or sha(new.encode()) != NEW_TYPE_SHA256:
        raise ValueError("This oracle covers only the pinned old/new theorem-type pair")
    return old, new


def restore_source_annotation(theorem_type: str) -> str:
    """Restore source notation that standalone pretty text cannot re-elaborate.

    The old and new pinned strings have identical occurrences here. These
    repairs are copied from the authored theorem signature; the semantic
    comparison is still performed by the kernel against the actual theorem.
    """
    for printed, source, count in PARSE_REPAIRS:
        if theorem_type.count(printed) != count:
            raise ValueError(f"The exact Navier parse-repair scope changed for {printed}")
        theorem_type = theorem_type.replace(printed, source)
    return theorem_type


def generated_source(old: str, new: str) -> str:
    def axiom(label: str, theorem_type: str) -> str:
        return f"axiom {label} :\n  " + theorem_type.replace("\n", "\n  ") + "\n"

    return (
        "import AnalysisDefsTargets.NavierStokes\nimport Lean\n"
        "universe u_1 u_2\nopen scoped Topology ContDiff BigOperators\n"
        "namespace LeanPrintFidelity.NavierType\n"
        + axiom("historical", restore_source_annotation(old))
        + axiom("current", restore_source_annotation(new))
        + "end LeanPrintFidelity.NavierType\n\n" + kernel_source() + "\n"
        + "open Lean Meta Elab Command\n"
        "run_elab do\n"
        "  let report ← LeanPrintFidelity.checkStatementTypes "
        "#[(`NavierStokes.GenericTupleRealization.exists_realization, "
        "`LeanPrintFidelity.NavierType.current), "
        "(`LeanPrintFidelity.NavierType.current, "
        "`LeanPrintFidelity.NavierType.historical)]\n"
        '  logInfo m!"FIDELITY_JSON:{report.compress}"\n'
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path,
                        default=ROOT / "output/acceptance/fidelity-navier-type.json")
    args = parser.parse_args()
    report: dict = {"contract": "Navier-index246-exact-kernel-type-v1", "declaration": NAME,
                    "index": INDEX, "status": "fail"}
    try:
        old, new = inputs()
        if not IMPORT.is_file():
            raise OSError(f"Required compiled Navier import is absent: {IMPORT}")
        source = generated_source(old, new)
        report.update({
            "historicalTypeSha256": OLD_TYPE_SHA256,
            "currentTypeSha256": NEW_TYPE_SHA256,
            "elaborationParseRepair": [
                {"printed": printed, "source": replacement, "occurrencesPerType": count}
                for printed, replacement, count in PARSE_REPAIRS
            ],
            "historicalJsonSha256": sha(OLD.read_bytes()),
            "currentJsonSha256": sha(NEW.read_bytes()),
            "compiledImportSha256": sha(IMPORT.read_bytes()),
            "checkerSourceSha256": sha(Path(__file__).read_bytes()),
            "kernelHelperSha256": sha(KERNEL.read_bytes()),
            "generatedSourceSha256": sha(source.encode()),
            "toolchain": (ROOT / "lean-toolchain").read_text().strip(),
        })
        with tempfile.TemporaryDirectory(prefix="leanprint-navier-type-") as scratch:
            source_path = Path(scratch) / "NavierType.lean"
            source_path.write_text(source)
            result = subprocess.run(["lean", str(source_path)], cwd=ROOT, env=lean_environment(),
                                    text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        markers = REPORT_MARKER.findall(result.stdout)
        report["exitCode"] = result.returncode
        if result.returncode == 0 and len(markers) == 1:
            kernel = json.loads(markers[0])
            report["kernel"] = kernel
            if (kernel.get("status") == "pass" and kernel.get("negativeControlRejected") is True
                    and kernel.get("typeEqualities") == 2):
                report["status"] = "pass"
        if report["status"] != "pass":
            report["compilerOutput"] = result.stdout
    except (OSError, ValueError, RuntimeError) as error:
        report["setupError"] = str(error)
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n")
    print(f"Navier exact type pair: {report['status']}; report: {args.report}")
    return 0 if report["status"] == "pass" else 1


if __name__ == "__main__":
    raise SystemExit(main())
