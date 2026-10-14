"""Generate narrowly adapted companions for frozen Lean presentation assertions.

The copied corpus is the historical oracle and remains byte-for-byte intact.
Every edit below is tied to an exact frozen source hash and a single source
line. The resulting sidecar records each changed line for review.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[3]
FROZEN = ROOT / "tests/corpus/analysisdefs"
OUTPUT = ROOT / ".local/corpus-companion"
LEDGER = Path(__file__).with_name("fb06.json")

PINS = {
    "tests/AnalysisPresentationRepairs.lean": "4f4294277897621b6c5d5c4fb328839f81bb5c0233fb1dd1f8670036286561f5",
    "tests/AnalysisRelations.lean": "45c1a932b6bdab155e90155a3f0b6dfe2efd78ce3e5adbbfbb810a3656f9cf46",
    "tests/ClassicalAnalysis.lean": "9d475c067dd330a292c4aeb5cbc8574aeacd553c12e91ccced302375d0350b48",
    "tests/ExplicitTypes.lean": "3ad6072dcb8d3f7b4f75c1d49df70badf48c0a07e454a2c003de764ea18200e5",
    "tests/FormulaGrouping.lean": "0cf0533d8cbd1866de79070f73e8e88b75c9c70739c86e140c7a503a13cfc90b",
    "tests/Renderer.lean": "d782acc4430693acad612efe58db93cb40308339da510a55722ef69ab6154ac3",
    "tests/QuantifiedBounds.lean": "6b7d7747adedeebaf7ffc782a30d4ea3ad9a7b7bf0d17ab61cd4d2beb76627eb",
    "tests/Records.lean": "535af8ef9860b897a5f9b9e11be8e35794aaf09fbf337085201d1f949828913a",
    "tests/SpaceHierarchy.lean": "6e5ddecb06b04480c01e48af0f08f4de29a26f269ad39bac4df36ff3645c4f25",
    "tests/BasicStructures.lean": "056c3d8f68bee7b912a29dc25683a6976704e8e9a35b168a199af9f64a84b70c",
}

# New typed ingress/output shapes replace only the archived assertion boundary.
# The mathematical expression on each line remains the exact captured source.
MANUAL = {
    "tests/BasicStructures.lean": [
        (114, 'Pi.single i (1 : ℝ) j', '(Pi.single i (1 : ℝ) : Fin 4 → ℝ) j',
         "pin the intended constant-family codomain for current Mathlib elaboration"),
        (120, '#basic (ℝ →ᵇ ℝ)', 'open scoped BoundedContinuousFunction\n#basic (ℝ →ᵇ ℝ)',
         "open Mathlib's bounded-continuous-function notation locally at the assertion"),
    ],
    "tests/Records.lean": [
        (53, 'contains "PrintUnsupported"', 'contains "\\\\LeanCode{OrdinaryDefinition}"',
         "typed visible fallback for an unregistered constant"),
    ],
    "tests/Renderer.lean": [
        (215, 'contains "\\\\PrintUnsupported"', 'contains "\\\\LeanCode{LinearMap.trace"',
         "typed visible fallback retains the trace's Lean identity"),
        (246, 'contains "\\\\PrintUnsupported"',
         'contains "\\\\LeanCode{match b with | true => 1 | false => 2}"',
         "typed visible fallback retains all match branches"),
        (217, 'tex "An extensible record", ', '',
         "delay Parcel selection until its authored projection annotation is registered"),
        (223, 'attribute [tex_name "w"] Parcel.value',
         'attribute [tex_name "w"] Parcel.value\nattribute [tex "An extensible record"] Parcel',
         "select Parcel after its projection annotation without changing the structure"),
    ],
    "tests/SpaceHierarchy.lean": [
        (77, 'groups.toList.map (·.tex)', 'groups.toList.map (·.tex.plain)',
         "typed Tex callback returns the plain string only at the test boundary"),
    ],
}

MANUAL_BLOCKS = {
    "tests/QuantifiedBounds.lean": [
        (73, r'''  let p := (bindings[0]!.getObjVal? "type").toOption.getD Json.null
  let logical := (p.getObjVal? "logical").toOption.getD Json.null
  unless (logical.getObjValAs? String "kind").toOption == some "scope" &&
      ((strings logical).splitOn "\\leq").length > 2 do
''', r'''  let premises := (tree.getObjValAs? (Array Json) "premises").toOption.getD #[]
  unless premises.size == 1 do throwError "Grouped assumption lost its one canonical premise: {tree}"
  let logical := premises[0]!
  let children := (logical.getObjValAs? (Array Json) "children").toOption.getD #[]
  unless (logical.getObjValAs? String "kind").toOption == some "group" &&
      (logical.getObjValAs? String "role").toOption == some "sequence" &&
      children.size == 2 &&
      children.all (fun child => (child.getObjValAs? String "kind").toOption == some "scope") &&
      ((strings logical).splitOn "\\leq").length > 2 do
''', "canonical ordered premises are attached to the assumption scope"),
        (85, r'''  let p := (bindings[0]!.getObjVal? "type").toOption.getD Json.null
  let logical := (p.getObjVal? "logical").toOption.getD Json.null
  unless (logical.getObjValAs? String "kind").toOption == some "scope" &&
      ((strings logical).splitOn "There exists").length > 1 do
''', r'''  unless bindings.size == 1 do throwError "Expected one nested assumption: {tree}"
  let premises := (tree.getObjValAs? (Array Json) "premises").toOption.getD #[]
  unless premises.size == 1 do throwError "Nested assumption lost its canonical premise: {tree}"
  let logical := premises[0]!
  let inner := (logical.getObjVal? "body").toOption.getD Json.null
  unless (logical.getObjValAs? String "kind").toOption == some "scope" &&
      (logical.getObjValAs? String "label").toOption == some "For every" &&
      (inner.getObjValAs? String "label").toOption == some "There exists" &&
      ((strings logical).splitOn "0 <").length > 1 do
''', "nested forall and existential remain inside the assumption premise"),
    ],
}


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def frozen_data(name: str) -> bytes:
    if name not in PINS:
        raise ValueError(f"Unpinned companion fixture: {name}")
    data = (FROZEN / name).read_bytes()
    if digest(data) != PINS[name]:
        raise ValueError(f"Frozen companion source changed: {name}")
    manifest = json.loads((ROOT / "tests/corpus/manifest.json").read_text())
    rows = [row for row in manifest["testFiles"] if row["relativeSource"] == name]
    if len(rows) != 1 or rows[0]["sha256"] != PINS[name]:
        raise ValueError(f"Companion pin disagrees with corpus manifest: {name}")
    return data


def fb06_companion(name: str) -> tuple[bytes, dict]:
    """Change only the literal expected fragment on approved source-authored lines."""
    data = frozen_data(name)
    ledger = json.loads(LEDGER.read_text())
    cases = [case for case in ledger["cases"] if case["fixture"] == name]
    lines = data.decode().splitlines(keepends=True)
    edits = []
    for case in cases:
        index = case["line"] - 1
        line = lines[index]
        if case["sourceExpression"] not in data.decode():
            raise ValueError(f"Authored expression absent: {name}:{case['line']}")
        old, new = case["oldExpectedFragment"], case["newExpectedFragment"]
        escaped_old = json.dumps(old, ensure_ascii=False)[1:-1]
        escaped_new = json.dumps(new, ensure_ascii=False)[1:-1]
        candidates = [(old, new), (escaped_old, escaped_new)]
        matches = [(before, after) for before, after in candidates if line.count(before) == 1]
        # An old fragment without a backslash matches either source form.
        # Its replacement still needs the syntax of the enclosing Lean string.
        if escaped_old == old and len(matches) == 2:
            matches = [matches[0] if 'r"' in line else matches[1]]
        if len(matches) != 1:
            raise ValueError(f"Expected fragment is absent or ambiguous: {name}:{case['line']}")
        before, after = matches[0]
        adapted = line.replace(before, after)
        if adapted == line:
            raise ValueError(f"No companion change: {name}:{case['line']}")
        lines[index] = adapted
        edits.append({"line": case["line"], "kind": "FB-06 explicit source type",
                      "oldLine": line.rstrip("\n"), "newLine": adapted.rstrip("\n"),
                      "sourceExpression": case["sourceExpression"]})
    result = "".join(lines).encode()
    metadata = {"schema": 1, "fixture": name, "originalSha256": digest(data),
                "generatedSha256": digest(result), "ledgerSha256": digest(LEDGER.read_bytes()),
                "generatorSha256": digest(Path(__file__).read_bytes()), "edits": edits}
    return result, metadata


def companion(name: str) -> tuple[bytes, dict]:
    result, metadata = fb06_companion(name)
    lines = result.decode().splitlines(keepends=True)
    for line_number, old, new, reason in MANUAL.get(name, []):
        index = line_number - 1
        original_line = lines[index]
        if original_line.count(old) != 1:
            raise ValueError(f"Manual adaptation anchor absent or ambiguous: {name}:{line_number}")
        adapted = original_line.replace(old, new)
        lines[index] = adapted
        metadata["edits"].append({"line": line_number, "kind": reason,
                                  "oldLine": original_line.rstrip("\n"),
                                  "newLine": adapted.rstrip("\n")})
    result = "".join(lines).encode()
    for line_number, old, new, reason in MANUAL_BLOCKS.get(name, []):
        original_lines = frozen_data(name).decode().splitlines(keepends=True)
        if not original_lines[line_number - 1].startswith(old.splitlines()[0]):
            raise ValueError(f"Block adaptation line pin mismatch: {name}:{line_number}")
        if result.count(old.encode()) != 1:
            raise ValueError(f"Block adaptation absent or ambiguous: {name}:{line_number}")
        result = result.replace(old.encode(), new.encode())
        metadata["edits"].append({"line": line_number, "kind": reason,
                                  "oldBlock": old, "newBlock": new})
    metadata["generatedSha256"] = digest(result)
    return result, metadata


def generate(name: str) -> Path:
    result, metadata = companion(name)
    target = OUTPUT / name
    target.parent.mkdir(parents=True, exist_ok=True)
    if not target.is_file() or target.read_bytes() != result:
        target.write_bytes(result)
    sidecar = target.with_suffix(".provenance.json")
    expected_sidecar = json.dumps(metadata, ensure_ascii=False, indent=2) + "\n"
    if not sidecar.is_file() or sidecar.read_text() != expected_sidecar:
        sidecar.write_text(expected_sidecar)
    return target


if __name__ == "__main__":
    for fixture in PINS:
        print(generate(fixture))
