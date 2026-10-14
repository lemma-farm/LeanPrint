#!/usr/bin/env python3
"""Capture read-only legacy test sources and compact rendering baselines.

The source checkouts are intentionally dirty. This records copied bytes and their
hashes, rather than pretending the files correspond to a Git commit. It never
invokes Lake, npm, a renderer, or a build in either source checkout.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import subprocess


REPO = Path(__file__).resolve().parents[1]
CORPUS = REPO / "tests/corpus"
DEFAULT_ANALYSIS = Path("/home/jaume/Projects/AnalysisDefs")
DEFAULT_LIVE = Path("/home/jaume/Projects/Research/ChatGPT/LiveVerso")

LEAN_BEHAVIOR = {
    "Renderer": "Native notation, scopes, fields, binders, records, coordinates, and rejection diagnostics match embedded #renders/#guard_msgs assertions.",
    "Reference": "Literal source, private names, inherited parameters, and ordinary keywords remain in the reference export.",
    "UpstreamDocument": "Reference document uses the upstream Verso route.",
    "LocalExposure": "Local presentation attributes have the same visibility as the eager registry.",
    "Unpack": "Native destructuring preserves dependent fields and printed local bindings.",
    "QuantifiedBounds": "Nested quantified bounds preserve the placement of separately documented assertions.",
    "SpaceHierarchy": "Real/complex normed and inner-product structures receive their correct hierarchy labels.",
    "Records": "Structure schema, inherited fields, and field-name template validation are preserved.",
    "FormulaGrouping": "Logical formula grouping follows nested binders and branches.",
    "AnalysisPresentationRepairs": "The shared analysis profile renders repaired analysis forms without target-specific rewrites.",
}

PYTHON_BEHAVIOR = {
    "test_document": "Generated document layout retains declaration order, full fields, logical scope, formula content, and escaped comments.",
    "test_reference": "Reference JSON and HTML preserve source slices and elaborated signatures.",
    "test_implications": "Implication and branch layout retains hypothesis/conclusion scope.",
    "check": "Run CKN build twice, all Lean fixtures, Python tests, kernel comparison, and byte-for-byte output reproducibility.",
    "check_targets": "Build CKN, Heat, and KdV targets twice; check declaration/field coverage and reproducibility.",
    "verify_targets": "Kernel-check target types and bodies against the frozen pre-notation sources; report intentional API migrations.",
    "verify_statements": "Kernel-check the three CKN theorem types against the pinned original source.",
    "pinned_reference": "Fetch the pinned CKN comparator and reject a SHA256 mismatch before statement comparison.",
}

TS_BEHAVIOR = {
    "shared-printer": "Independent PDF and live paths agree on consumed presentation layout and formulas.",
    "leanprint": "Incremental CKN and Navier–Stokes declaration export, mathematical rendering, and HTML typesetting remain correct.",
    "browser": "Browser displays math, preserves interaction and source navigation, rejects unsafe HTML, and meets its timing guard.",
    "performance": "Compact and full renderings have identical displayed formulas for Coarse De Giorgi, CKN, and KdV.",
    "render-command": "#render selection, order, titles, and repeated inclusions match PDF export.",
    "destructuring": "Live layouts preserve destructuring and local bindings in KdV and synthetic examples.",
    "fallback": "KdV and unfamiliar terms retain an explicit readable Lean fallback.",
    "notation": "Native mathematical notation and TeX output preserve operand order and scope.",
    "parameter-names": "Displayed parameter names preserve source identity across rendering.",
    "navigation": "Source positions and declaration navigation remain accurate.",
}

TARGET_EXPECTATIONS = {
    "ckn-expressions.json": {"declarations": 17, "structureFields": 22, "proofPlaceholders": 3},
    "ckn-reference.json": {"declarations": 31, "structureFields": 22},
    "ckn-targets.json": {"declarations": 9, "structureFields": 10, "proofPlaceholders": 0},
    "heat-targets.json": {"declarations": 4, "structureFields": 0, "proofPlaceholders": 0},
    "kdv-targets.json": {"declarations": 9, "structureFields": 10, "proofPlaceholders": 0},
    "coarse-de-giorgi.json": {"declarations": 51, "structureFields": 20, "proofPlaceholders": 0},
    "coarse-de-giorgi-mathlib.json": {"declarations": 55, "structureFields": 20, "proofPlaceholders": 0},
    "navier-stokes.json": {"declarations": 873, "structureFields": 937, "proofPlaceholders": 213},
}

CONSUMER_LAKEFILE = '''name = "AnalysisDefs"
version = "0.1.0"
defaultTargets = ["AnalysisDefs", "AnalysisDefsTargets", "AnalysisDefsTests"]

[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "v4.35.0-rc2"

[[require]]
name = "leanprint-mathlib"
path = "../../../../packages/mathlib"

[[lean_lib]]
name = "AnalysisDefs"
globs = ["AnalysisDefs", "AnalysisDefs.+"]

[[lean_lib]]
name = "AnalysisDefsTargets"
globs = ["AnalysisDefsTargets", "AnalysisDefsTargets.+"]

[[lean_lib]]
name = "AnalysisDefsTests"
globs = ["AnalysisDefsTests", "AnalysisDefsTests.+"]
'''


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def git_snapshot(root: Path) -> dict:
    def run(*args: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(["git", "-C", str(root), *args], capture_output=True, text=True)

    head = run("rev-parse", "--verify", "HEAD")
    status = run("status", "--porcelain=v1", "--untracked-files=all")
    lines = status.stdout.splitlines() if status.returncode == 0 else []
    return {
        "head": head.stdout.strip() if head.returncode == 0 else None,
        "headState": "commit" if head.returncode == 0 else "unborn-or-unavailable",
        "dirty": bool(lines),
        "statusEntries": len(lines),
        "workingTreeStatus": lines,
    }


def assertion_info(path: Path, data: bytes) -> dict:
    source = data.decode("utf-8", errors="replace")
    stem = path.stem
    if path.suffix == ".lean":
        markers = re.findall(r"(?m)^\s*(#renders\b|#guard_msgs\s+in\b|#check_[\w]+\b|#natural\b|#pretty\b)", source)
        return {
            "assertionCategory": "lean-elaboration-and-rendering",
            "assertionCount": len(markers),
            "assertionMarkers": {name: markers.count(name) for name in sorted(set(markers))},
            "expectedBehavior": LEAN_BEHAVIOR.get(stem, f"{stem} compiles and its embedded renderer assertions succeed."),
        }
    if path.name.startswith("test_") and path.suffix == ".py":
        names = re.findall(r"(?m)^\s+def (test_\w+)\(", source)
        return {
            "assertionCategory": "python-document-and-export",
            "assertionCount": len(names),
            "assertionNames": names,
            "expectedBehavior": PYTHON_BEHAVIOR.get(stem, "All original Python assertions pass."),
        }
    if path.suffix == ".py":
        return {"assertionCategory": "python-validation-driver", "expectedBehavior": PYTHON_BEHAVIOR.get(stem, "Original validation driver succeeds.")}
    if path.suffix == ".ts":
        names = re.findall(r"\btest(?:\.skip)?\(\s*['\"`]([^'\"`]+)", source)
        key = stem.replace(".test", "").replace(".spec", "")
        return {
            "assertionCategory": "typescript-browser" if key == "browser" else "typescript-runtime-and-adapter",
            "assertionCount": len(names),
            "assertionNames": names,
            "expectedBehavior": TS_BEHAVIOR.get(key, "All original named TypeScript assertions pass."),
        }
    if path.suffix == ".cjs":
        return {"assertionCategory": "browser-validation-driver", "expectedBehavior": "Reference page has all source blocks and signatures, typeset math, no script errors or horizontal overflow."}
    return {"assertionCategory": "fixture", "expectedBehavior": "Source bytes and SHA256 remain unchanged."}


def copied_file(source: Path, destination: Path) -> dict:
    data = source.read_bytes()
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(data)
    return {"source": str(source), "corpusPath": str(destination.relative_to(REPO)), "sha256": sha(data), "bytes": len(data)}


def artifact(source: Path, root: Path, copy_to: Path | None = None) -> dict:
    data = source.read_bytes()
    row = {"source": str(source), "relativeSource": str(source.relative_to(root)), "sha256": sha(data), "bytes": len(data)}
    if copy_to:
        copy_to.parent.mkdir(parents=True, exist_ok=True)
        copy_to.write_bytes(data)
        row["goldenPath"] = str(copy_to.relative_to(REPO))
    if source.suffix == ".json" and len(data) < 20_000_000:
        try:
            obj = json.loads(data)
            if isinstance(obj, dict) and isinstance(obj.get("declarations"), list):
                declarations = obj["declarations"]
                row["metrics"] = {
                    "declarations": len(declarations),
                    "structureFields": sum(len(d.get("fields", [])) for d in declarations if isinstance(d, dict)),
                    "proofPlaceholders": sum(bool(d.get("hasSorry")) for d in declarations if isinstance(d, dict)),
                    "namesSha256": sha(json.dumps([d.get("name") for d in declarations if isinstance(d, dict)], ensure_ascii=False, separators=(",", ":")).encode()),
                }
                if source.name in TARGET_EXPECTATIONS:
                    row["independentExpectation"] = TARGET_EXPECTATIONS[source.name]
        except (ValueError, TypeError):
            row["invalidJson"] = True
    return row


def presentation_rows(original: dict) -> list[dict]:
    """Project one export onto ordered visible formulas and exact layout hashes."""
    rows = []
    visible_keys = ("name", "nameTex", "title", "section", "kind", "isProp", "hasSorry",
                    "doc", "leanType", "lhs", "type", "definition", "fields", "parameters",
                    "parents", "logicalPresentation", "htmlMacros", "newPage")
    for declaration in original["declarations"]:
        visible = {key: declaration[key] for key in visible_keys if key in declaration}
        encoded = json.dumps(visible, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()
        fields = declaration.get("fields", [])
        rows.append({
            "name": declaration["name"],
            "kind": declaration.get("kind"),
            "title": declaration.get("title"),
            "hasSorry": bool(declaration.get("hasSorry")),
            "leanType": declaration.get("leanType"),
            "typeTex": declaration.get("type", {}).get("tex"),
            "definitionTex": declaration.get("definition", {}).get("tex"),
            "fields": [{"name": f.get("name"), "nameTex": f.get("nameTex"),
                        "bindingTex": f.get("bindingTex"), "typeTex": f.get("type", {}).get("tex")}
                       for f in fields],
            "logicalPresentationSha256": sha(json.dumps(declaration.get("logicalPresentation"), ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()) if "logicalPresentation" in declaration else None,
            "visiblePresentationSha256": sha(encoded),
        })
    return rows


def semantic_snapshot(source: Path, destination: Path) -> dict:
    """Freeze visible formulas/structure and a full presentation hash per entry."""
    original = json.loads(source.read_text())
    rows = presentation_rows(original)
    summary = {
        "schema": 1,
        "source": str(source),
        "sourceSha256": sha(source.read_bytes()),
        "declarations": len(rows),
        "structureFields": sum(len(row["fields"]) for row in rows),
        "proofPlaceholders": sum(row["hasSorry"] for row in rows),
        "entries": rows,
    }
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_text(json.dumps(summary, ensure_ascii=False, indent=2) + "\n")
    return {"source": str(source), "expectedPath": str(destination.relative_to(REPO)),
            "sha256": sha(destination.read_bytes()), "bytes": destination.stat().st_size,
            "comparison": "ordered names; exact root TeX, field TeX/names, source type, and full visible-presentation SHA256 per declaration"}


def capture(analysis: Path, live: Path) -> dict:
    leanprint = analysis / "tools/leanprint"
    sources = {"analysisdefs": analysis, "liveverso": live}
    result = {
        "schema": 1,
        "capturedAtUtc": datetime.now(timezone.utc).isoformat(),
        "captureKind": "non-atomic dirty working-tree byte snapshot",
        "sourceRepositories": {name: {"path": str(root), "git": git_snapshot(root)} for name, root in sources.items()},
        "sourceFiles": [],
        "testFiles": [],
        "outputArtifacts": [],
        "licenseFiles": [],
        "semanticSnapshots": [],
        "adaptedProjectConfiguration": {},
        "expectations": TARGET_EXPECTATIONS,
    }

    sets = [
        ("analysisdefs", leanprint, [*sorted((leanprint / "tests").rglob("*")), *sorted((leanprint / "examples").glob("*.lean")), *sorted((leanprint / "targets").glob("*.lean"))]),
        ("liveverso", live, [*sorted((live / "tests").rglob("*")), *sorted((live / "examples").glob("*.lean")), *sorted((live / "benchmarks/fixtures").rglob("*"))]),
    ]
    allowed = {".lean", ".py", ".ts", ".cjs", ".html", ".json", ".md", ".txt"}
    for origin, source_root, files in sets:
        for file in files:
            if not file.is_file() or file.suffix not in allowed or "__pycache__" in file.parts:
                continue
            dest = CORPUS / origin / file.relative_to(source_root)
            row = copied_file(file, dest)
            row.update({"repository": origin, "relativeSource": str(file.relative_to(source_root))})
            if "/tests/" in str(file) or file.parent.name == "tests":
                row.update(assertion_info(file, file.read_bytes()))
                result["testFiles"].append(row)
            else:
                row.update({"assertionCategory": "source-fixture", "expectedBehavior": "Original fixture text is preserved exactly."})
            result["sourceFiles"].append(row)

    # These are the source consumers needed for an isolated compiler migration.
    # They total about 2 MB; the original Lake dependency/build tree is excluded.
    project_files = [analysis / name for name in ("AnalysisDefs.lean", "AnalysisDefsTargets.lean",
                      "AnalysisDefsTests.lean", "lean-toolchain",
                      "library.json", "catalog.json", "LICENSE", "NOTICE.md")]
    project_files.extend(sorted((analysis / "LICENSES").glob("*.txt")))
    for directory in ("AnalysisDefs", "AnalysisDefsTargets", "AnalysisDefsTests"):
        project_files.extend(sorted((analysis / directory).rglob("*.lean")))
    for file in project_files:
        row = copied_file(file, CORPUS / "projects/analysisdefs" / file.relative_to(analysis))
        row.update({"repository": "analysisdefs", "relativeSource": str(file.relative_to(analysis)),
                    "assertionCategory": "consumer-source-snapshot",
                    "expectedBehavior": "Compile against the replacement presentation modules without changing mathematical source."})
        result["sourceFiles"].append(row)

    # Keep the original configuration as provenance. The runnable consumer
    # package uses the new core/mathlib profile and has no old source-lib paths.
    for name in ("lakefile.toml", "lake-manifest.json"):
        file = analysis / name
        row = copied_file(file, CORPUS / "provenance/analysisdefs" / ("original-" + name))
        row.update({"repository": "analysisdefs", "relativeSource": name,
                    "assertionCategory": "original-project-configuration",
                    "expectedBehavior": "Exact pre-migration project configuration for provenance only."})
        result["sourceFiles"].append(row)
    adapted = CORPUS / "projects/analysisdefs/lakefile.toml"
    adapted.write_text(CONSUMER_LAKEFILE)
    result["adaptedProjectConfiguration"] = {
        "path": str(adapted.relative_to(REPO)),
        "sha256": sha(adapted.read_bytes()),
        "sourceOriginal": "tests/corpus/provenance/analysisdefs/original-lakefile.toml",
        "reason": "Require the new LeanPrint mathlib profile and shared Mathlib; omit source-only legacy LeanPrint/LeanTeX libraries.",
    }

    licenses = [
        ("analysisdefs", analysis / "LICENSE"),
        ("analysisdefs", analysis / "NOTICE.md"),
        ("analysisdefs", leanprint / "vendor/LICENSE"),
        ("analysisdefs", leanprint / "vendor/UPSTREAM.md"),
        ("liveverso", live / "LICENSE"),
        ("liveverso", live / "NOTICE"),
    ]
    licenses.extend(("analysisdefs", file) for file in sorted((analysis / "LICENSES").glob("*.txt")))
    for origin, file in licenses:
        row = copied_file(file, CORPUS / "licenses" / origin / file.relative_to(sources[origin]))
        row["repository"] = origin
        result["licenseFiles"].append(row)

    for file in sorted((analysis / "output/pdf").iterdir()):
        if file.is_file() and file.suffix in {".json", ".tex", ".pdf"}:
            compact = file.name.endswith(".audit.json") or file.name.endswith("-validation.json") or file.name in {
                "targets-validation.json", "ckn-reference.json", "reference-tests.json",
                "renderer-tests.json", "ckn-expressions.json"}
            cap = 3_000_000 if file.name in {"renderer-tests.json", "ckn-expressions.json"} else 70_000
            dest = CORPUS / "golden/analysisdefs/output/pdf" / file.name if compact and file.stat().st_size <= cap else None
            row = artifact(file, analysis, dest)
            row["repository"] = "analysisdefs"
            row["assertionCategory"] = "exact-output-sha256" if not compact else "compact-golden-and-sha256"
            result["outputArtifacts"].append(row)
            if file.name in TARGET_EXPECTATIONS:
                expected = CORPUS / "expected" / (file.stem + ".presentation.json")
                result["semanticSnapshots"].append(semantic_snapshot(file, expected))
    scope_file = analysis / "output/predicate-scope.json"
    if scope_file.is_file():
        row = artifact(scope_file, analysis, CORPUS / "golden/analysisdefs/output/predicate-scope.json")
        row.update({"repository": "analysisdefs", "assertionCategory": "compact-golden-and-sha256"})
        result["outputArtifacts"].append(row)
    for file in [analysis / "output/reference/ckn/html-single/index.html", analysis / "output/reference/fixture/html-single/index.html"]:
        if file.exists():
            row = artifact(file, analysis)
            row.update({"repository": "analysisdefs", "assertionCategory": "reference-html-sha256"})
            result["outputArtifacts"].append(row)
    for file in sorted((live / "artifacts").rglob("*")):
        if file.is_file() and file.suffix in {".json", ".png"}:
            rel = file.relative_to(live)
            compact = file.suffix == ".json" and rel.parts[1] in {"ckn", "kdv", "navier-stokes"} and file.stat().st_size <= 64_000
            dest = CORPUS / "golden/liveverso" / rel if compact else None
            row = artifact(file, live, dest)
            row.update({"repository": "liveverso", "assertionCategory": "release-artifact-sha256"})
            result["outputArtifacts"].append(row)

    result["counts"] = {
        "analysisLeanTestFiles": sum(x["repository"] == "analysisdefs" and x["relativeSource"].startswith("tests/") and x["relativeSource"].endswith(".lean") for x in result["testFiles"]),
        "analysisPythonTestAndDriverFiles": sum(x["repository"] == "analysisdefs" and x["relativeSource"].endswith(".py") for x in result["testFiles"]),
        "analysisPythonNamedTests": sum(x.get("assertionCount", 0) for x in result["testFiles"] if x["assertionCategory"] == "python-document-and-export"),
        "analysisLeanAssertionMarkers": sum(x.get("assertionCount", 0) for x in result["testFiles"] if x["assertionCategory"] == "lean-elaboration-and-rendering"),
        "liveTypeScriptTestFiles": sum(x["repository"] == "liveverso" and x["relativeSource"].startswith("tests/") and x["relativeSource"].endswith(".ts") for x in result["testFiles"]),
        "liveNamedTests": sum(x.get("assertionCount", 0) for x in result["testFiles"] if x["assertionCategory"].startswith("typescript")),
        "copiedSourceFiles": len(result["sourceFiles"]),
        "consumerProjectFiles": len(project_files),
        "copiedGoldens": sum("goldenPath" in x for x in result["outputArtifacts"]),
        "semanticSnapshots": len(result["semanticSnapshots"]),
        "hashedOutputArtifacts": len(result["outputArtifacts"]),
    }
    manifest = CORPUS / "manifest.json"
    manifest.parent.mkdir(parents=True, exist_ok=True)
    manifest.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
    return result


def verify() -> None:
    manifest = json.loads((CORPUS / "manifest.json").read_text())
    for item in [*manifest["sourceFiles"], *manifest["licenseFiles"], *manifest["semanticSnapshots"], *[x for x in manifest["outputArtifacts"] if "goldenPath" in x]]:
        relative = item.get("corpusPath", item.get("goldenPath", item.get("expectedPath")))
        path = REPO / relative
        assert sha(path.read_bytes()) == item["sha256"], f"Corrupt corpus copy: {relative}"
    config = manifest["adaptedProjectConfiguration"]
    assert sha((REPO / config["path"]).read_bytes()) == config["sha256"], "Corrupt adapted lakefile"
    print(json.dumps(manifest["counts"], indent=2))


def compare_json(candidate: Path, target: str) -> None:
    expected_path = CORPUS / "expected" / (target + ".presentation.json")
    expected = json.loads(expected_path.read_text())
    actual = presentation_rows(json.loads(candidate.read_text()))
    old = expected["entries"]
    changes = []
    for index in range(max(len(old), len(actual))):
        before = old[index] if index < len(old) else None
        after = actual[index] if index < len(actual) else None
        if before == after:
            continue
        fields = sorted(set(before or {}) | set(after or {}))
        changes.append({
            "index": index,
            "expectedName": before.get("name") if before else None,
            "actualName": after.get("name") if after else None,
            "changedFields": [field for field in fields if (before or {}).get(field) != (after or {}).get(field)],
        })
    report = {
        "target": target,
        "candidate": str(candidate),
        "matched": not changes,
        "expectedDeclarations": len(old),
        "actualDeclarations": len(actual),
        "changedDeclarations": len(changes),
        "firstChanges": changes[:20],
    }
    print(json.dumps(report, ensure_ascii=False, indent=2))
    if changes:
        raise SystemExit(1)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--analysisdefs", type=Path, default=DEFAULT_ANALYSIS)
    parser.add_argument("--liveverso", type=Path, default=DEFAULT_LIVE)
    parser.add_argument("--verify", action="store_true", help="verify corpus bytes without reading source repositories")
    parser.add_argument("--compare-json", type=Path, help="compare a candidate legacy-schema export against a captured target")
    parser.add_argument("--target", choices=sorted(name.removesuffix(".json") for name in TARGET_EXPECTATIONS),
                        help="target stem for --compare-json")
    args = parser.parse_args()
    if args.compare_json:
        if not args.target:
            parser.error("--compare-json also requires --target")
        compare_json(args.compare_json.resolve(), args.target)
    elif args.verify:
        verify()
    else:
        result = capture(args.analysisdefs.resolve(), args.liveverso.resolve())
        print(json.dumps(result["counts"], indent=2))


if __name__ == "__main__":
    main()
