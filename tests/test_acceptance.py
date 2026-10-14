"""Independent corpus expectations and checks for generated target artifacts.

The eight expected files were captured from source projects before the new
renderers. Never rewrite them from a LeanPrint output. `scripts/validate.py`
calls `check_generated` in full mode; missing products are reported as blocked.
"""
from __future__ import annotations

import hashlib
import importlib.util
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

# Human-reviewed, source-anchored changes to the full pinned CKN definition
# bodies. Each pair is a whole-string digest: no global TeX normalization can
# hide another change in the same body. The other changed bodies remain red.
REVIEWED_CKN_BODIES = {
    "CKNChallenge.SatisfiesLocalEnergyInequality": {
        "old": "44dd91c02aa5bc78e2d23e206b4f674baffe52e489211d33a42f47e66d691c62",
        "new": "50a81d70bc5b363990f84f7e9d17abbacb3df5aba86a56d98027b0a57a307f2c",
        "source": ("2 * ∫ z in Ω ×ˢ I, ⟪data.Dxu z, data.Dxu z⟫ₕₛ * ψ z",
                   "‖data.u z‖ ^ 2"),
        "review": "docs/reviews/CKN_DELTA_LEDGER.md; lines 195–202",
    },
    "CKNChallenge.singularSet": {
        "old": "eb4f5df7bda7813512c2d9a936026e4c920c41a0ca7058fb7543789fbab8f2b8",
        "new": "74dc03631d829f7dc271e2ff875e3d452f961d0ce8550daaaec896d6ab421561",
        "source": ("{z ∈ Ω ×ˢ I | ¬IsHolderRegularPoint u z}",),
        "review": "docs/reviews/CKN_DELTA_LEDGER.md; lines 269–271",
    },
    "CKNChallenge.betaSq": {
        "old": "5ee3816f366eed81ebfa8867d2a3896146b3c3138cac55deef6180dfe46e36f4",
        "new": "5f36c9f95238a19e878c5bad93025cacc0d2e5df167f8c1ce07d2acbfd01b891",
        "source": ("(ENNReal.ofReal r)⁻¹ *",
                   "∫⁻ z in Q r z₀, ENNReal.ofReal ⟪Dₓu z, Dₓu z⟫ₕₛ"),
        "review": "docs/reviews/CKN_DELTA_LEDGER.md; lines 293–297",
    },
}

# The source uses `g 0`, so the old g_x display was wrong. These are exact
# whole-field replacements, not a variable-name normalization rule.
REVIEWED_NAVIER_FIELDS = {
    ("NavierStokes.PrimaryRepresentatives.ReferenceCone", "theta_neg", "typeTex"):
        (r"g_{x} < 0", r"g_{0} < 0"),
    ("NavierStokes.PrimaryRepresentatives.ReferenceCone", "opening_pos", "typeTex"):
        (r"0 < 2 \cdot F \cdot g_{x} + \lVert g\rVert^{2}",
         r"0 < 2 \cdot F \cdot g_{0} + \lVert g\rVert^{2}"),
}


def _reviewed_navier_field(declaration: str, field: str, property_name: str,
                           old: Any, new: Any) -> bool:
    expected = REVIEWED_NAVIER_FIELDS.get((declaration, field, property_name))
    if expected is None or (old, new) != expected:
        return False
    source = ROOT / "tests/corpus/projects/analysisdefs/AnalysisDefsTargets/NavierStokes.lean"
    frozen_sha = "fcec3e4b832751455f3275c8afe1d9f74fee16db181818fd8d57f47b1ccfb5ca"
    data = source.read_bytes()
    if digest(data) != frozen_sha:
        return False
    authored = data.decode("utf-8")
    return ("structure ReferenceCone (F : ℝ) (g : Plane) : Prop where" in authored and
            "theta_neg : g 0 < 0" in authored and
            "opening_pos : 0 < 2 * F * g 0 + ‖g‖ ^ 2" in authored)


def _comma_break_only(old: Any, new: Any) -> bool:
    """Accept only newly inserted TeX line-break hints directly after commas.

    The exact original character/control-sequence stream must otherwise be
    unchanged. This does not normalize grouping, symbols, names, operands,
    source text or authored non-comma break positions.
    """
    if not isinstance(old, str) or not isinstance(new, str) or old == new:
        return False
    before = after = additions = 0
    hint = r"\allowbreak"
    while after < len(new):
        if (new.startswith(hint, after) and after > 0 and new[after - 1] == "," and
                not old.startswith(hint, before)):
            after += len(hint)
            additions += 1
        elif before < len(old) and old[before] == new[after]:
            before += 1
            after += 1
        else:
            return False
    return before == len(old) and additions > 0


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def read_json(path: Path) -> Any:
    return json.loads(path.read_text(encoding="utf-8"))


def iter_json_array(path: Path, key: str):
    """Decode one top-level JSON array member at a time.

    A full Navier legacy export is over 100 MB; materializing every nested
    expression at once uses several GB. This keeps only the source string and
    one declaration object live while retaining the standard JSON decoder's
    exact Unicode and escape handling. It deliberately rejects missing or
    non-array keys rather than treating them as empty inventories.
    """
    source = path.read_text(encoding="utf-8")
    decoder = json.JSONDecoder()
    length = len(source)
    def whitespace(index: int) -> int:
        while index < length and source[index].isspace():
            index += 1
        return index
    def finish_object(index: int) -> None:
        """Validate the remainder after the streamed array, if any."""
        while True:
            index = whitespace(index)
            if index < length and source[index] == "}":
                if whitespace(index + 1) != length:
                    raise ValueError("Trailing data after top-level JSON object")
                return
            if index >= length or source[index] != ",":
                raise ValueError("Malformed top-level JSON object after array")
            name, index = decoder.raw_decode(source, whitespace(index + 1))
            if not isinstance(name, str) or name == key:
                raise ValueError("Invalid or repeated top-level JSON key")
            index = whitespace(index)
            if index >= length or source[index] != ":":
                raise ValueError("Malformed top-level JSON member after array")
            _, index = decoder.raw_decode(source, whitespace(index + 1))
    index = whitespace(0)
    if index >= length or source[index] != "{":
        raise ValueError("Expected top-level JSON object")
    index += 1
    while True:
        index = whitespace(index)
        if index >= length or source[index] == "}":
            raise KeyError(f"Missing top-level {key!r} array")
        property_name, index = decoder.raw_decode(source, index)
        if not isinstance(property_name, str):
            raise ValueError("Top-level JSON key is not text")
        index = whitespace(index)
        if index >= length or source[index] != ":":
            raise ValueError("Malformed top-level JSON member")
        index = whitespace(index + 1)
        if property_name == key:
            if index >= length or source[index] != "[":
                raise ValueError(f"Top-level {key!r} is not an array")
            index += 1
            while True:
                index = whitespace(index)
                if index >= length:
                    raise ValueError(f"Unterminated {key!r} array")
                if source[index] == "]":
                    finish_object(index + 1)
                    return
                value, index = decoder.raw_decode(source, index)
                yield value
                index = whitespace(index)
                if index < length and source[index] == ",":
                    index += 1
                    continue
                if index < length and source[index] == "]":
                    finish_object(index + 1)
                    return
                raise ValueError(f"Malformed {key!r} array")
        _, index = decoder.raw_decode(source, index)
        index = whitespace(index)
        if index < length and source[index] == ",":
            index += 1
            continue
        if index < length and source[index] == "}":
            raise KeyError(f"Missing top-level {key!r} array")
        raise ValueError("Malformed top-level JSON object")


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

    def test_transport_hash_adapter_does_not_hide_math_or_authored_assets(self) -> None:
        frozen = read_json(CORPUS / "golden/analysisdefs/output/pdf/ckn-expressions.json")
        self.assertEqual(len(frozen["declarations"]), snapshot("ckn-expressions")["declarations"])
        with tempfile.TemporaryDirectory(prefix="leanprint-parity-probe-") as temporary:
            path = Path(temporary) / "candidate.json"
            augmented = json.loads(json.dumps(frozen))
            expr = augmented["declarations"][0]["type"]
            self.assertIn("tex", expr)
            expr["references"] = ["transport-id"]
            expr["fragments"] = [{"kind": "text", "tex": expr["tex"]}]
            path.write_text(json.dumps(augmented), encoding="utf-8")
            self.assertEqual(_compare_legacy(path, "ckn-expressions")[0]["status"], "pass")
            self.assertEqual(_compare_legacy(path, "ckn-expressions")[1]["status"], "pass")
            expr["tex"] += "+1"
            path.write_text(json.dumps(augmented), encoding="utf-8")
            self.assertEqual(_compare_legacy(path, "ckn-expressions")[0]["status"], "fail")
            expr["tex"] = frozen["declarations"][0]["type"]["tex"]
            expr["fragments"] = [{"kind": "fallback", "tex": expr["tex"],
                                  "generatedLean": "different visible fallback"}]
            path.write_text(json.dumps(augmented), encoding="utf-8")
            self.assertEqual(_compare_legacy(path, "ckn-expressions")[1]["status"], "blocked")
            expr["fragments"] = [{"kind": "text", "tex": expr["tex"]}]
            augmented["declarations"][0]["htmlMacros"] = {
                "authored": {"tex": "visible macro", "references": ["author choice"],
                             "fragments": [{"kind": "text", "tex": "visible macro"}]}}
            path.write_text(json.dumps(augmented), encoding="utf-8")
            self.assertEqual(_compare_legacy(path, "ckn-expressions")[1]["status"], "blocked")

    def test_reference_proof_enrichment_is_checked_independently(self) -> None:
        frozen = read_json(CORPUS / "golden/analysisdefs/output/pdf/ckn-reference.json")
        proofs = {entry["name"]: bool(entry["hasSorry"])
                  for entry in snapshot("ckn-expressions")["entries"]}
        with tempfile.TemporaryDirectory(prefix="leanprint-reference-probe-") as temporary:
            path = Path(temporary) / "reference.json"
            for entry in frozen["declarations"]:
                entry["hasSorry"] = proofs.get(entry["name"], False)
            path.write_text(json.dumps(frozen), encoding="utf-8")
            self.assertEqual(_compare_legacy(path, "ckn-reference")[0]["status"], "pass")
            self.assertEqual(_compare_legacy(path, "ckn-reference")[1]["status"], "pass")
            frozen["declarations"][0]["hasSorry"] = True
            path.write_text(json.dumps(frozen), encoding="utf-8")
            self.assertEqual(_compare_legacy(path, "ckn-reference")[0]["status"], "fail")

    def test_reference_literal_source_adapter_has_one_exact_named_edit(self) -> None:
        frozen = read_json(CORPUS / "golden/analysisdefs/output/pdf/ckn-reference.json")
        declarations = frozen["declarations"]
        self.assertEqual(declarations[11]["name"], "CKNChallenge.NSEData")
        declarations[11]["source"] = declarations[11]["source"].replace(
            'tex "Navier–Stokes data", ', "", 1)
        for entry in declarations[12:]:
            entry["line"] += 1
            entry["endLine"] += 1
        with tempfile.TemporaryDirectory(prefix="leanprint-reference-source-") as temporary:
            path = Path(temporary) / "reference.json"
            path.write_text(json.dumps(frozen), encoding="utf-8")
            self.assertEqual(_compare_reference_literal(path)["status"], "pass")
            declarations[12]["source"] += "\n-- unexpected change"
            path.write_text(json.dumps(frozen), encoding="utf-8")
            self.assertEqual(_compare_reference_literal(path)["status"], "fail")

    def test_source_spans_must_name_a_pinned_fixture(self) -> None:
        with tempfile.TemporaryDirectory(prefix="leanprint-unpinned-source-") as temporary:
            source = Path(temporary) / "untracked.lean"
            source.write_text("theorem fabricated : True := trivial", encoding="utf-8")
            plan = {"sourceSpan": {"file": str(source), "startByte": 0,
                                   "endByte": 7, "text": "theorem"}}
            self.assertEqual(_source_integrity(plan, "ckn-expressions")["status"], "fail")

    def test_migration_span_must_cover_original_and_named_edit_bytes(self) -> None:
        metadata = {
            "unchangedRanges": [
                {"generatedStartByte": 0, "generatedEndByte": 3,
                 "originalStartByte": 0, "originalEndByte": 3},
                {"generatedStartByte": 5, "generatedEndByte": 8,
                 "originalStartByte": 3, "originalEndByte": 6}],
            "edits": [{"generatedStartByte": 3, "generatedEndByte": 5,
                       "replacement": "XY", "kind": "fixture-edit"}],
        }
        self.assertTrue(_migration_span_matches(1, 7, "bcXYde", b"abcXYdef",
                                                b"abcdef", metadata))
        self.assertFalse(_migration_span_matches(1, 7, "bcXYde", b"abcXYdef",
                                                 b"abZdef", metadata))
        metadata["edits"][0]["replacement"] = "XZ"
        self.assertFalse(_migration_span_matches(1, 7, "bcXYde", b"abcXYdef",
                                                 b"abcdef", metadata))

    def test_available_legacy_export_is_audited_before_plan_exists(self) -> None:
        source = CORPUS / "golden/analysisdefs/output/pdf/ckn-reference.json"
        with tempfile.TemporaryDirectory(prefix="leanprint-incomplete-target-") as temporary:
            folder = Path(temporary) / "ckn-reference"
            folder.mkdir()
            (folder / "legacy.json").write_bytes(source.read_bytes())
            rows = [row for row in check_generated(Path(temporary))
                    if row.get("target") == "ckn-reference"]
            statuses = {(row["gate"], row["status"]) for row in rows}
            self.assertIn(("legacy-visible-text", "pass"), statuses)
            self.assertIn(("legacy-wire-diagnostic", "pass"), statuses)
            self.assertIn(("plan-export", "blocked"), statuses)

    def test_coverage_cannot_hide_a_missing_planned_occurrence(self) -> None:
        names = [entry["name"] for entry in snapshot("ckn-reference")["entries"]]
        selected = [{"key": f"selection/{i}", "declarationId": name,
                     "disposition": "render", "reason": None}
                    for i, name in enumerate(names)]
        declarations = [{"id": name, "occurrenceKey": f"occurrence/{i}",
                         "selectionKey": f"selection/{i}"}
                        for i, name in enumerate(names)]
        rendered = [{"declarationId": row["id"], "occurrenceKey": row["occurrenceKey"],
                     "selectionKey": row["selectionKey"]} for row in declarations]
        plan = {"declarations": declarations,
                "coverage": {"version": 1, "selectionKnown": True,
                             "accountingComplete": True, "selected": selected,
                             "rendered": rendered, "fallback": [], "unavailable": [],
                             "omitted": [],
                             "counts": {"selected": len(selected), "rendered": len(rendered),
                                        "fallback": 0, "unavailable": 0, "omitted": 0}},
                "diagnostics": {"version": 1, "entries": []}}
        self.assertEqual(_compare_coverage(plan, "ckn-reference")["status"], "pass")
        plan["coverage"]["rendered"] = rendered[:-1]
        plan["coverage"]["counts"]["rendered"] -= 1
        self.assertEqual(_compare_coverage(plan, "ckn-reference")["status"], "fail")

    def test_full_frozen_definition_body_is_an_independent_oracle(self) -> None:
        original = CORPUS / "golden/analysisdefs/output/pdf/ckn-expressions.json"
        with tempfile.TemporaryDirectory(prefix="leanprint-body-oracle-") as temporary:
            path = Path(temporary) / "legacy.json"
            path.write_bytes(original.read_bytes())
            self.assertEqual(_compare_frozen_bodies(path, "ckn-expressions")["status"], "pass")
            changed = read_json(path)
            changed["declarations"][0]["definition"]["body"]["tex"] += "+1"
            path.write_text(json.dumps(changed, ensure_ascii=False), encoding="utf-8")
            self.assertEqual(_compare_frozen_bodies(path, "ckn-expressions")["status"], "fail")

    def test_source_reviewed_body_deltas_are_whole_string_exact(self) -> None:
        original = read_json(CORPUS / "golden/analysisdefs/output/pdf/ckn-expressions.json")
        entry = next(entry for entry in original["declarations"] if
                     entry["name"] == "CKNChallenge.SatisfiesLocalEnergyInequality")
        prior = entry["definition"]["body"]["tex"]
        self.assertEqual(prior.count("D_xu_{"), 2)
        self.assertEqual(prior.count("\\lvert u_{\\mathit{data}}(z)\\rvert"), 2)
        entry["definition"]["body"]["tex"] = (
            prior.replace("D_xu_{", "{D_xu}_{")
                 .replace("\\lvert u_{\\mathit{data}}(z)\\rvert",
                          "\\lVert u_{\\mathit{data}}(z)\\rVert"))
        with tempfile.TemporaryDirectory(prefix="leanprint-reviewed-body-") as temporary:
            path = Path(temporary) / "legacy.json"
            path.write_text(json.dumps(original, ensure_ascii=False), encoding="utf-8")
            checked = _compare_frozen_bodies(path, "ckn-expressions")
            self.assertEqual(checked["status"], "pass", checked)
            self.assertEqual(checked["reviewedBodyDeltas"],
                             ["CKNChallenge.SatisfiesLocalEnergyInequality"])
            entry["definition"]["body"]["tex"] += "\\,"
            path.write_text(json.dumps(original, ensure_ascii=False), encoding="utf-8")
            self.assertEqual(_compare_frozen_bodies(path, "ckn-expressions")["status"], "fail")

    def test_wire_diagnostic_cannot_override_migration_fidelity(self) -> None:
        target = "ckn-reference"
        names = ("legacy-visible-text", "frozen-definition-bodies",
                 "navier-mixed-error-fallback", "plan-contract",
                 "selection-coverage", "document-inventory", "declaration-order",
                 "source-semantics", "source-provenance", "renderer-trace",
                 "reference-source-literal-parity")
        rows = [issue(name, "pass", "independent evidence", target) for name in names]
        rows.extend(issue("generated-output", "pass", "artifact", target) for _ in range(4))
        wire = issue("legacy-wire-diagnostic", "blocked", "new wire fields", target)
        wire.update(diagnosticOnly=True, logicalMismatchCount=0,
                    logicalOldHashMatches=0)
        rows.append(wire)
        self.assertEqual(_migration_fidelity(rows, target)["status"], "pass")
        rows[0]["status"] = "fail"
        self.assertEqual(_migration_fidelity(rows, target)["status"], "fail")

    def test_streamed_declaration_reader_preserves_unicode_and_order(self) -> None:
        with tempfile.TemporaryDirectory(prefix="leanprint-stream-json-") as temporary:
            path = Path(temporary) / "sample.json"
            path.write_text(json.dumps({"title": "Ω", "declarations":
                                        [{"name": "α", "tex": "\\mathbb R"},
                                         {"name": "β", "tex": "∞"}],
                                        "assets": {}}, ensure_ascii=False), encoding="utf-8")
            self.assertEqual([row["name"] for row in iter_json_array(path, "declarations")],
                             ["α", "β"])
            self.assertEqual(list(iter_json_array(path, "declarations"))[1]["tex"], "∞")
            with self.assertRaises(KeyError):
                list(iter_json_array(path, "missing"))
            path.write_text(path.read_text(encoding="utf-8") + " unexpected", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "Trailing data"):
                list(iter_json_array(path, "declarations"))

    def test_contract_v2_blocks_are_the_only_declaration_index(self) -> None:
        first = {"id": "A", "occurrenceKey": "a"}
        second = {"id": "B", "occurrenceKey": "b"}
        blocks = [{"kind": "section", "children": [
            {"kind": "declaration", "value": first},
            {"kind": "group", "children": [{"kind": "declaration", "value": second}]}]}]
        self.assertEqual(_plan_declarations({"contractVersion": 2, "blocks": blocks}),
                         [first, second])
        with self.assertRaisesRegex(ValueError, "must not duplicate"):
            _plan_declarations({"contractVersion": 2, "blocks": blocks,
                                "declarations": [first, second]})
        with self.assertRaisesRegex(ValueError, "disagrees"):
            _plan_declarations({"contractVersion": 1, "blocks": blocks,
                                "declarations": [second, first]})

    def test_named_navier_proof_fallback_preserves_its_source_arguments(self) -> None:
        with tempfile.TemporaryDirectory(prefix="leanprint-fallback-source-") as temporary:
            path = Path(temporary) / "legacy.json"
            field = {"name": "mixed_error", "type": {
                "tex": "\\LeanCode{referenceCoefficients \\char8943{}}",
                "leanSource": "referenceCoefficients ⋯ referenceCoefficients ⋯"}}
            entry = {"name": "NavierStokes.NaturalProfile.ProfileFamily",
                     "sourceSpan": {"text": "d.coefficients.epsilon_pos " * 2},
                     "fields": [field]}
            path.write_text(json.dumps({"declarations": [entry]}), encoding="utf-8")
            self.assertEqual(_compare_named_fallback(path, "navier-stokes")["status"], "fail")
            field["type"]["leanSource"] = ("referenceCoefficients d.coefficients.epsilon_pos "
                                           "referenceCoefficients d.coefficients.epsilon_pos")
            field["type"]["fallbackSources"] = [field["type"]["leanSource"]]
            field["type"]["tex"] = "\\LeanCode{referenceCoefficients proof arguments}"
            path.write_text(json.dumps({"declarations": [entry]}), encoding="utf-8")
            self.assertEqual(_compare_named_fallback(path, "navier-stokes")["status"], "pass")

    def test_source_corrected_navier_reference_cone_is_exactly_scoped(self) -> None:
        for (declaration, field, property_name), (old, new) in REVIEWED_NAVIER_FIELDS.items():
            self.assertTrue(_reviewed_navier_field(declaration, field, property_name, old, new))
            self.assertFalse(_reviewed_navier_field(declaration, field, property_name,
                                                    old, new + "x"))
            self.assertFalse(_reviewed_navier_field(declaration, field + "Other",
                                                    property_name, old, new))

    def test_comma_break_review_preserves_the_entire_math_stream(self) -> None:
        self.assertTrue(_comma_break_only(r"F(x, y)=G(x, y)",
                                          r"F(x,\allowbreak y)=G(x,\allowbreak y)"))
        self.assertFalse(_comma_break_only(r"F(x, y)", r"F(x,\allowbreak z)"))
        self.assertFalse(_comma_break_only(r"F(x, y)", r"F(x, y)\allowbreak"))
        self.assertFalse(_comma_break_only(r"F(x, y)", r"F(x,\allowbreak y)+1"))


def issue(gate: str, status: str, detail: str, target: str | None = None) -> dict:
    result = {"gate": gate, "status": status, "detail": detail}
    if target is not None:
        result["target"] = target
    return result


def _all_spans(node: Any, path: str = "$") -> list[tuple[str, dict]]:
    found: list[tuple[str, dict]] = []
    pending = [(path, node)]
    while pending:
        location, value = pending.pop()
        if isinstance(value, dict):
            if {"file", "startByte", "endByte", "text"} <= value.keys():
                found.append((location, value))
            pending.extend((f"{location}.{key}", child)
                           for key, child in reversed(list(value.items())))
        elif isinstance(value, list):
            pending.extend((f"{location}[{index}]", child)
                           for index, child in reversed(list(enumerate(value))))
    return found


def _verified_migration(source: Path) -> dict | None:
    """Check a generated source against the pinned adapter and its sidecar."""
    overlay_root = (ROOT / ".local/migration-source").resolve()
    if not source.is_relative_to(overlay_root):
        return None
    script = ROOT / "scripts/migration_sources.py"
    spec = importlib.util.spec_from_file_location("_leanprint_migration_sources", script)
    if spec is None or spec.loader is None:
        raise ValueError("Migration source verifier cannot be loaded")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    verify = getattr(module, "verify_provenance", None)
    if verify is None:
        raise ValueError("Migration source verifier is unavailable")
    metadata = verify(source)
    if not isinstance(metadata, dict):
        raise ValueError("Migration source has no verified provenance sidecar")
    return metadata


def _migration_span_matches(start: int, end: int, text: str, generated: bytes,
                            original: bytes, metadata: dict) -> bool:
    """Independently check every unchanged/edited byte in a generated span."""
    if generated[start:end].decode("utf-8") != text:
        return False
    segments: list[tuple[int, int, bytes]] = []
    for row in metadata["unchangedRanges"]:
        gs, ge = row["generatedStartByte"], row["generatedEndByte"]
        if ge - gs != row["originalEndByte"] - row["originalStartByte"]:
            return False
        left, right = max(start, gs), min(end, ge)
        if left < right:
            os = row["originalStartByte"] + left - gs
            if os < row["originalStartByte"] or os + right - left > row["originalEndByte"]:
                return False
            segments.append((left, right, original[os:os + right - left]))
    for row in metadata["edits"]:
        gs, ge = row["generatedStartByte"], row["generatedEndByte"]
        left, right = max(start, gs), min(end, ge)
        if left < right:
            if not isinstance(row.get("kind"), str) or not row["kind"]:
                return False
            replacement = row["replacement"].encode("utf-8")
            segments.append((left, right, replacement[left - gs:right - gs]))
    cursor = start
    for left, right, source_slice in sorted(segments):
        if left != cursor or generated[left:right] != source_slice:
            return False
        cursor = right
    return cursor == end


def _source_integrity(plan: dict, target: str) -> dict:
    spans = _all_spans(plan)
    if not spans:
        return issue("source-provenance", "fail", "No exact source spans in exported plan", target)
    sources = source_map()
    pinned_hashes = {(ROOT / row["corpusPath"]).resolve(): row["sha256"]
                     for row in read_json(MANIFEST)["sourceFiles"]}
    pinned_copies = set(pinned_hashes)
    source_bytes: dict[Path, bytes] = {}
    migrations: dict[Path, dict] = {}
    unresolved: list[str] = []
    invalid: list[str] = []
    migrated_spans = 0
    edited_spans = 0
    for location, span in spans:
        file_name = span["file"]
        if file_name in sources:
            source = sources[file_name].resolve()
        else:
            named = Path(file_name)
            source = (named if named.is_absolute() else ROOT / named).resolve()
        migrated = source not in pinned_copies
        if migrated and source not in migrations:
            try:
                metadata = _verified_migration(source)
                if metadata is None:
                    raise ValueError("source is neither pinned nor a verified migration")
                original = (ROOT / metadata["original"]).resolve()
                if original not in pinned_copies:
                    raise ValueError("migration original is not a pinned source fixture")
                if (ROOT / metadata["generated"]).resolve() != source:
                    raise ValueError("migration sidecar names another generated source")
                if metadata["originalSha256"] != pinned_hashes[original]:
                    raise ValueError("migration original hash differs from pinned manifest")
                if digest(original.read_bytes()) != pinned_hashes[original]:
                    raise ValueError("migration original bytes differ from pinned manifest")
                if metadata["generatorSha256"] != digest(
                        (ROOT / "scripts/migration_sources.py").read_bytes()):
                    raise ValueError("migration generator hash differs from current script")
                if metadata["generatedSha256"] != digest(source.read_bytes()):
                    raise ValueError("migration generated bytes differ from sidecar")
                migrations[source] = metadata
            except (ValueError, KeyError, TypeError, OSError) as exc:
                invalid.append(f"{location}: unverified source {file_name}: {exc}")
                continue
        if migrated and source not in migrations:
            continue
        if not source.is_file():
            unresolved.append(f"{location}: {span['file']}")
            continue
        if source not in source_bytes:
            source_bytes[source] = source.read_bytes()
        data = source_bytes[source]
        start, end = span["startByte"], span["endByte"]
        if (type(start) is not int or type(end) is not int or start < 0 or
                end < start or end > len(data)):
            invalid.append(f"{location}: invalid byte range")
            continue
        try:
            actual = data[start:end].decode("utf-8")
        except UnicodeDecodeError:
            invalid.append(f"{location}: range splits a UTF-8 character")
            continue
        if actual != span["text"]:
            invalid.append(f"{location}: source text differs at byte range {start}:{end}")
        elif migrated:
            metadata = migrations[source]
            original = (ROOT / metadata["original"]).resolve()
            if original not in source_bytes:
                source_bytes[original] = original.read_bytes()
            try:
                mapped = _migration_span_matches(start, end, span["text"], data,
                                                 source_bytes[original], metadata)
            except (KeyError, TypeError, ValueError, UnicodeDecodeError) as exc:
                invalid.append(f"{location}: invalid migration mapping: {exc}")
                continue
            if not mapped:
                invalid.append(f"{location}: migration span lacks exact original/edit byte coverage")
            else:
                migrated_spans += 1
                if any(start < edit["generatedEndByte"] and end > edit["generatedStartByte"]
                       for edit in metadata["edits"]):
                    edited_spans += 1
    if invalid:
        return issue("source-provenance", "fail", "; ".join(invalid[:8]), target)
    if unresolved:
        return issue("source-provenance", "blocked", "; ".join(unresolved[:8]), target)
    return issue("source-provenance", "pass", f"Verified {len(spans)} exact UTF-8 source spans"
                 + (f", including {migrated_spans} verified migration spans "
                    f"({edited_spans} touch named edits)" if migrated_spans else ""), target)


def _field_names(decl: dict) -> list[str]:
    original = decl.get("logicalEvidence") or {}
    fields = original.get("fields", []) if isinstance(original, dict) else []
    if not fields and isinstance(original, dict) and isinstance(original.get("evidence"), dict):
        # Reference entries are intentionally literal planned declarations;
        # their original projection inventory lives in retained raw evidence.
        fields = original["evidence"].get("fields", [])
    if not fields:
        fields = [field.get("evidence", field) for field in decl.get("fields", [])]
    return [field.get("name", "") for field in fields]


def _block_declarations(blocks: list) -> list[dict]:
    """Independently derive the ordered declaration index from block nodes."""
    found: list[dict] = []
    pending = list(reversed(blocks))
    while pending:
        block = pending.pop()
        if not isinstance(block, dict):
            raise ValueError("Document block is not an object")
        if block.get("kind") == "declaration":
            value = block.get("value")
            if not isinstance(value, dict):
                raise ValueError("Declaration block has no object value")
            found.append(value)
        children = block.get("children", [])
        if not isinstance(children, list):
            raise ValueError("Document block children are not an array")
        pending.extend(reversed(children))
    return found


def _plan_declarations(plan: dict) -> list[dict]:
    """Validate v1 duplicate index or v2 blocks-only transport."""
    blocks = plan.get("blocks")
    if not isinstance(blocks, list):
        raise ValueError("No ordered blocks array")
    actual = _block_declarations(blocks)
    if plan.get("contractVersion") == 1:
        copied = plan.get("declarations")
        if not isinstance(copied, list) or copied != actual:
            raise ValueError("Version 1 declaration index disagrees with blocks")
    elif plan.get("contractVersion") == 2:
        if "declarations" in plan:
            raise ValueError("Version 2 must not duplicate declarations outside blocks")
    else:
        raise ValueError(f"Unknown contractVersion {plan.get('contractVersion')!r}")
    return actual


def _compare_coverage(plan: dict, target: str) -> dict:
    """Audit the actual selected/rendered/fallback/omitted partition."""
    coverage = plan.get("coverage")
    if not isinstance(coverage, dict) or coverage.get("version") != 1:
        return issue("selection-coverage", "fail", "Missing coverage contract version 1", target)
    if coverage.get("selectionKnown") is not True or coverage.get("accountingComplete") is not True:
        return issue("selection-coverage", "fail",
                     "Source selection inventory is unknown or accounting is incomplete", target)
    names = ("selected", "rendered", "fallback", "unavailable", "omitted")
    if any(not isinstance(coverage.get(name), list) for name in names):
        return issue("selection-coverage", "fail", "Coverage partition is not five arrays", target)
    selected, rendered, fallback, unavailable, omitted = (coverage[name] for name in names)
    counts = coverage.get("counts")
    if not isinstance(counts, dict) or any(counts.get(name) != len(coverage[name]) for name in names):
        return issue("selection-coverage", "fail", "Coverage counts disagree with arrays", target)
    declarations = plan.get("declarations", [])
    if not isinstance(declarations, list):
        return issue("selection-coverage", "fail", "No declaration inventory", target)
    expected_count = snapshot(target)["declarations"]
    if len(rendered) + len(fallback) != len(declarations) or len(declarations) != expected_count:
        return issue("selection-coverage", "fail",
                     f"Emitted {len(rendered) + len(fallback)} occurrences for "
                     f"{len(declarations)} declarations; frozen count {expected_count}", target)
    if not all(isinstance(entry, dict) for group in (selected, rendered, fallback,
                                                     unavailable, omitted) for entry in group):
        return issue("selection-coverage", "fail", "Coverage entry is not an object", target)
    selection_keys = [entry.get("key") for entry in selected]
    if any(not isinstance(key, str) or not key for key in selection_keys) or \
            len(set(selection_keys)) != len(selection_keys):
        return issue("selection-coverage", "fail", "Selection keys are empty or repeated", target)
    if unavailable != [entry for entry in selected if entry.get("disposition") == "unavailable"] or \
            omitted != [entry for entry in selected if entry.get("disposition") == "omitted"]:
        return issue("selection-coverage", "fail", "Unavailable/omitted partition differs", target)
    if any(not entry.get("reason") for entry in unavailable + omitted):
        return issue("selection-coverage", "fail", "Omission has no source reason", target)
    emitted = rendered + fallback
    emitted_keys = [(entry.get("occurrenceKey"), entry.get("declarationId"),
                     entry.get("selectionKey")) for entry in emitted]
    plan_keys = [(entry.get("occurrenceKey"), entry.get("id"), entry.get("selectionKey"))
                 for entry in declarations]
    if len(set(emitted_keys)) != len(emitted_keys) or set(emitted_keys) != set(plan_keys):
        return issue("selection-coverage", "fail",
                     "Coverage occurrences do not exactly match planned declarations", target)
    selected_by_key = {entry["key"]: entry for entry in selected}
    for occurrence, declaration_id, selection_key in emitted_keys:
        selection = selected_by_key.get(selection_key)
        if (selection is None or selection.get("disposition") != "render" or
                selection.get("declarationId") not in (None, declaration_id)):
            return issue("selection-coverage", "fail",
                         f"Unselected or wrongly attributed occurrence {occurrence}", target)
    if any(entry.get("disposition") == "render" and
           sum(item[2] == entry["key"] for item in emitted_keys) != 1 for entry in selected):
        return issue("selection-coverage", "fail", "Rendered selection has no unique occurrence", target)
    diagnostics = plan.get("diagnostics")
    if (not isinstance(diagnostics, dict) or diagnostics.get("version") != 1 or
            not isinstance(diagnostics.get("entries"), list)):
        return issue("selection-coverage", "fail", "Missing versioned diagnostics", target)
    fallback_keys = {(entry["selectionKey"], entry["occurrenceKey"]) for entry in fallback}
    logged_fallbacks = {(entry.get("selectionKey"), entry.get("occurrenceKey"))
                        for entry in diagnostics["entries"] if isinstance(entry, dict) and
                        entry.get("code") == "presentation.fallback"}
    if fallback_keys != logged_fallbacks:
        return issue("selection-coverage", "fail",
                     "Generated Lean fallback is missing or misattributed in diagnostics", target)
    return issue("selection-coverage", "pass",
                 f"{len(selected)} selected; {len(rendered)} rendered, {len(fallback)} fallback, "
                 f"{len(unavailable)} unavailable, {len(omitted)} omitted; "
                 f"{len(declarations)} planned occurrences accounted for", target)


def _compare_plan(plan: dict, target: str) -> list[dict]:
    expected = snapshot(target)
    reference_proofs = ({entry["name"]: bool(entry["hasSorry"])
                         for entry in snapshot("ckn-expressions")["entries"]}
                        if target == "ckn-reference" else {})
    results: list[dict] = []
    if plan.get("schema") != 3:
        return [issue("plan-schema", "fail", f"Expected schema 3, got {plan.get('schema')!r}", target)]
    if plan.get("contractVersion") not in (1, 2):
        return [issue("plan-contract", "fail",
                      f"Expected contractVersion 1 or 2, got {plan.get('contractVersion')!r}", target)]
    try:
        actual = _plan_declarations(plan)
    except ValueError as exc:
        return [issue("document-inventory", "fail", str(exc), target)]
    results.append(issue("plan-contract", "pass",
                         f"Schema 3 contractVersion {plan['contractVersion']}", target))
    results.append(_compare_coverage({**plan, "declarations": actual}, target))
    results.append(issue("document-inventory", "pass",
                         f"All {len(actual)} declarations derive once from ordered blocks", target))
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
        if target == "ckn-reference" or original_kind in {"notation", "abbrev", "instance"}:
            original = new.get("logicalEvidence") or {}
            evidence_kind = (original.get("evidence") or {}).get("kind") if isinstance(original, dict) else None
            if planned_kind != "literal" or new.get("sourceKind", evidence_kind) != original_kind:
                mismatches.append(f"{i}:{prior['name']} lost legacy kind {original_kind}")
        elif planned_kind != original_kind:
            mismatches.append(f"{i}:{prior['name']} kind {planned_kind!r} != {original_kind!r}")
        for key in ("leanType", "hasSorry"):
            expected_value = (reference_proofs.get(prior["name"], False)
                              if target == "ckn-reference" and key == "hasSorry"
                              else prior.get(key))
            if new.get(key) != expected_value:
                mismatches.append(f"{i}:{prior['name']} {key} {new.get(key)!r} != {expected_value!r}")
        if _field_names(new) != [field["name"] for field in prior["fields"]]:
            mismatches.append(f"{i}:{prior['name']} original field order or inventory differs")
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


def _compare_legacy(path: Path, target: str) -> list[dict]:
    """Audit frozen visible text separately from the old JSON wire shape.

    The compact snapshot contains exact ordered root/field text and old
    per-entry structural hashes. A changed hash with identical captured text
    is still unreviewed, but is not falsely described as a mathematical text
    change: the new contract adds identities, source and logical structure.
    """
    declarations = iter_json_array(path, "declarations")
    expected = snapshot(target)["entries"]
    reference_proofs = ({entry["name"]: bool(entry["hasSorry"])
                         for entry in snapshot("ckn-expressions")["entries"]}
                        if target == "ckn-reference" else {})
    keys = ("name", "nameTex", "title", "section", "kind", "isProp", "hasSorry",
            "doc", "leanType", "lhs", "type", "definition", "fields", "parameters",
            "parents", "logicalPresentation", "htmlMacros", "newPage")
    text_mismatches: list[str] = []
    reviewed_visible: list[str] = []
    wire_mismatches: list[str] = []
    raw_matches = 0
    normalized_matches = 0
    logical_matches = 0
    logical_additions = 0
    logical_mismatches = 0
    def tex_of(value: Any) -> str | None:
        return value.get("tex") if isinstance(value, dict) else None
    def has_fallback(node: Any) -> bool:
        if isinstance(node, list):
            return any(has_fallback(item) for item in node)
        if isinstance(node, dict):
            return node.get("kind") == "fallback" or any(has_fallback(item)
                                                              for item in node.values())
        return False
    semantic_roots = {"type", "lhs", "definition", "fields", "parameters",
                      "parents", "logicalPresentation"}
    authored_children = {"doc", "htmlMacros", "source", "sourceSpan"}
    def strip_transport(value: Any, semantic: bool = False) -> Any:
        """Remove only newly emitted, non-printing expression evidence.

        The frozen exporter never emitted these navigation keys. Restrict the
        adapter to TeX-bearing nodes reached through declaration formula and
        binder fields. Authored maps and prose are never normalized merely
        because they happen to contain a `tex` or `references` key. Fallback
        source, `typedTex`, `expandedFrom`, `kind`, `id`, `tex`, and logical
        layout remain under exact hash because they can affect visible output.
        """
        if isinstance(value, list):
            return [strip_transport(item, semantic) for item in value]
        if not isinstance(value, dict):
            return value
        return {key: strip_transport(item, semantic and key not in authored_children)
                for key, item in value.items()
                if not (semantic and isinstance(value.get("tex"), str) and
                        isinstance(item, list) and
                        (key == "references" or
                         key == "fragments" and not has_fallback(item)))}
    def hash_visible(value: Any) -> str:
        return digest(json.dumps(value, ensure_ascii=False, sort_keys=True,
                                 separators=(",", ":")).encode())
    declaration_count = 0
    for index, new in enumerate(declarations):
        declaration_count += 1
        if index >= len(expected):
            continue
        old = expected[index]
        fields = new.get("fields", [])
        shown = [{"name": f.get("name"), "nameTex": f.get("nameTex"),
                  "bindingTex": f.get("bindingTex"), "typeTex": tex_of(f.get("type"))}
                 for f in fields]
        visible = {key: new[key] for key in keys if key in new}
        # Reference entries in the frozen schema omitted `hasSorry` entirely.
        # The new source-aware export records the three CKN proof markers; audit
        # these against the independently frozen pretty export below instead.
        if target == "ckn-reference":
            visible.pop("hasSorry", None)
        raw_hash = hash_visible(visible)
        normalized_hash = hash_visible({key: strip_transport(item, key in semantic_roots)
                                        for key, item in visible.items()})
        if raw_hash == old.get("visiblePresentationSha256"):
            raw_matches += 1
        elif normalized_hash == old.get("visiblePresentationSha256"):
            normalized_matches += 1
        else:
            wire_mismatches.append(f"{index}:{old['name']} old JSON hash")
        comparisons = {
            "name": new.get("name"), "kind": new.get("kind"),
            "title": new.get("title"),
            "leanType": new.get("leanType"), "hasSorry": bool(new.get("hasSorry")),
            "typeTex": tex_of(new.get("type")),
            "definitionTex": tex_of(new.get("definition")),
            "fields": shown,
        }
        for key, value in comparisons.items():
            expected_value = (reference_proofs.get(old["name"], False)
                              if target == "ckn-reference" and key == "hasSorry" and
                              "hasSorry" in new
                              else old.get(key))
            if value != expected_value:
                if key in ("typeTex", "definitionTex") and _comma_break_only(expected_value, value):
                    reviewed_visible.append(f"{index}:{old['name']}.{key}:comma-break")
                    continue
                if key == "fields" and isinstance(expected_value, list) and isinstance(value, list):
                    if len(value) != len(expected_value):
                        text_mismatches.append(f"{index}:{old['name']} fields count "
                                               f"{len(value)} != {len(expected_value)}")
                    for field_index, (current_field, old_field) in enumerate(zip(value, expected_value)):
                        changed = []
                        for field_key in ("name", "nameTex", "bindingTex", "typeTex"):
                            old_part, new_part = old_field.get(field_key), current_field.get(field_key)
                            if old_part == new_part:
                                continue
                            field_name = old_field.get("name", f"field[{field_index}]")
                            if target == "navier-stokes" and _reviewed_navier_field(
                                    old["name"], field_name, field_key, old_part, new_part):
                                reviewed_visible.append(f"{index}:{old['name']}.{field_name}.{field_key}")
                            elif field_key in ("bindingTex", "typeTex") and \
                                    _comma_break_only(old_part, new_part):
                                reviewed_visible.append(f"{index}:{old['name']}.{field_name}."
                                                        f"{field_key}:comma-break")
                            else:
                                changed.append(field_key)
                        if changed:
                            field_name = old_field.get("name", f"field[{field_index}]")
                            text_mismatches.append(f"{index}:{old['name']}.{field_name} "
                                                   f"{','.join(changed)}")
                else:
                    text_mismatches.append(f"{index}:{old['name']} {key}")
        if "logicalPresentation" in new:
            if old.get("logicalPresentationSha256") is None:
                logical_additions += 1
            else:
                logical_hash = hash_visible(strip_transport(new["logicalPresentation"], True))
                if logical_hash == old["logicalPresentationSha256"]:
                    logical_matches += 1
                else:
                    logical_mismatches += 1
                    wire_mismatches.append(f"{index}:{old['name']} old logical JSON hash")
        elif old.get("logicalPresentationSha256") is not None:
            logical_mismatches += 1
            wire_mismatches.append(f"{index}:{old['name']} missing old logical presentation")
    if declaration_count != len(expected):
        text_mismatches.append(f"count {declaration_count} != {len(expected)}")
        wire_mismatches.append(f"count {declaration_count} != {len(expected)}")
    visible = issue("legacy-visible-text", "fail" if text_mismatches else "pass",
                    "; ".join(text_mismatches[:20]) if text_mismatches else
                    f"All {len(expected)} ordered names, kinds, Lean types, proof markers, "
                    "titles and captured root/field TeX agree" +
                    (f" except {len(reviewed_visible)} exact source-reviewed field corrections"
                     if reviewed_visible else "") +
                    ("; reference proofs checked against frozen pretty export"
                     if target == "ckn-reference" else ""), target)
    visible["deltaCount"] = len(text_mismatches)
    visible["reviewedDeltas"] = reviewed_visible
    wire = issue("legacy-wire-diagnostic", "blocked" if wire_mismatches else "pass",
                 (f"Old JSON hashes: {raw_matches} raw exact, {normalized_matches} "
                  f"expression-transport-only, {len(wire_mismatches)} structurally different; "
                  f"logical trees: {logical_matches} old-hash exact, "
                  f"{logical_additions} new, {logical_mismatches} different" +
                  (f"; first: {'; '.join(wire_mismatches[:8])}" if wire_mismatches else "")), target)
    wire["diagnosticOnly"] = True
    wire["unreviewedDifferences"] = len(wire_mismatches)
    wire["logicalMismatchCount"] = logical_mismatches
    wire["logicalOldHashMatches"] = logical_matches
    wire["logicalAdditions"] = logical_additions
    return [visible, wire]


def _compare_frozen_bodies(path: Path, target: str) -> dict:
    """Check old visible definition bodies where a full original export exists.

    Compact snapshots capture root and field TeX, but not these body strings.
    Only the two CKN exports have full pinned original JSON. The reference
    export is source-literal and is audited by `_compare_reference_literal`.
    Never infer a body expectation from a newly generated renderer artifact.
    """
    gate = "frozen-definition-bodies"
    if target != "ckn-expressions":
        result = issue(gate, "pass", "No full old pretty-export body oracle; "
                       "captured root/field TeX and source/renderer gates apply", target)
        result["availableOldBodies"] = 0
        result["limitation"] = "No full original pretty-export definition bodies were captured"
        return result
    frozen_path = CORPUS / "golden/analysisdefs/output/pdf/ckn-expressions.json"
    try:
        frozen = read_json(frozen_path)["declarations"]
        current = read_json(path)["declarations"]
    except (OSError, KeyError, TypeError, json.JSONDecodeError) as exc:
        return issue(gate, "fail", f"Cannot read original/current body text: {exc}", target)
    if not isinstance(frozen, list) or not isinstance(current, list) or len(frozen) != len(current):
        return issue(gate, "fail", "Original/current declaration inventories differ", target)
    mismatches: list[str] = []
    reviewed: list[str] = []
    checked = 0
    pinned_source = (CORPUS / "analysisdefs/examples/CKN.lean").read_text(encoding="utf-8")
    for index, (old, new) in enumerate(zip(frozen, current)):
        if old.get("name") != new.get("name"):
            mismatches.append(f"{index}: declaration identity differs")
            continue
        old_definition = old.get("definition")
        if not isinstance(old_definition, dict):
            continue
        old_body = old_definition.get("body")
        if not isinstance(old_body, dict) or not isinstance(old_body.get("tex"), str):
            continue
        checked += 1
        new_definition = new.get("definition")
        new_body = new_definition.get("body") if isinstance(new_definition, dict) else None
        new_tex = new_body.get("tex") if isinstance(new_body, dict) else None
        if new_tex != old_body["tex"]:
            old_hash = digest(old_body["tex"].encode())
            new_hash = digest(new_tex.encode()) if isinstance(new_tex, str) else None
            approval = REVIEWED_CKN_BODIES.get(old["name"])
            if (approval and old_hash == approval["old"] and
                    new_hash == approval["new"] and
                    all(fragment in pinned_source for fragment in approval["source"])):
                reviewed.append(old["name"])
            else:
                mismatches.append(f"{index}:{old['name']}.definition.body.tex "
                                  f"old={old_hash[:12]} new={new_hash[:12] if new_hash else 'missing'}")
    result = issue(gate, "fail" if mismatches else "pass",
                   "; ".join(mismatches[:12]) if mismatches else
                   f"All {checked} full frozen definition body TeX strings agree "
                   f"or match {len(reviewed)} exact source-reviewed deltas", target)
    result["availableOldBodies"] = checked
    result["bodyDeltaCount"] = len(mismatches)
    result["reviewedBodyDeltas"] = reviewed
    return result


def _compare_named_fallback(path: Path, target: str) -> dict:
    """Check the one source-proven Navier proof argument elision exactly."""
    gate = "navier-mixed-error-fallback"
    if target != "navier-stokes":
        return issue(gate, "pass", "Named Navier proof fallback does not occur in this target", target)
    found = []
    for index, declaration in enumerate(iter_json_array(path, "declarations")):
        if not isinstance(declaration, dict) or \
                declaration.get("name") != "NavierStokes.NaturalProfile.ProfileFamily":
            continue
        for field in declaration.get("fields", []):
            if isinstance(field, dict) and field.get("name") == "mixed_error":
                found.append((index, declaration, field))
    if len(found) != 1:
        return issue(gate, "fail", f"Expected one named mixed_error field, found {len(found)}", target)
    index, declaration, field = found[0]
    source_span = declaration.get("sourceSpan") or {}
    authored = source_span.get("text", "") if isinstance(source_span, dict) else ""
    expression = field.get("type") or {}
    fallback = expression.get("leanSource", "") if isinstance(expression, dict) else ""
    fallback_sources = expression.get("fallbackSources", []) if isinstance(expression, dict) else []
    printed = expression.get("tex", "") if isinstance(expression, dict) else ""
    source_copies = (isinstance(fallback_sources, list) and len(fallback_sources) >= 1 and
                     all(isinstance(item, str) and
                         item.count("d.coefficients.epsilon_pos") == 2 and "⋯" not in item
                         for item in fallback_sources))
    valid = (isinstance(authored, str) and authored.count("d.coefficients.epsilon_pos") == 2 and
             isinstance(fallback, str) and fallback.count("referenceCoefficients") == 2 and
             fallback.count("d.coefficients.epsilon_pos") == 2 and "⋯" not in fallback and
             source_copies and isinstance(printed, str) and "\\char8943{}" not in printed)
    result = issue(gate, "pass" if valid else "fail",
                   "Both authored proof arguments survive in the shared fallback" if valid else
                   f"{index}:mixed_error fallback elides one or both authored "
                   "d.coefficients.epsilon_pos arguments", target)
    result["sourceProofArguments"] = authored.count("d.coefficients.epsilon_pos") if isinstance(authored, str) else 0
    result["fallbackProofArguments"] = fallback.count("d.coefficients.epsilon_pos") if isinstance(fallback, str) else 0
    return result


def _compare_reference_literal(path: Path) -> dict:
    """Keep CKN source-mode text exact across one documented source migration."""
    target = "ckn-reference"
    try:
        current = read_json(path)["declarations"]
        frozen = read_json(CORPUS / "golden/analysisdefs/output/pdf/ckn-reference.json")["declarations"]
    except (OSError, KeyError, TypeError, json.JSONDecodeError) as exc:
        return issue("reference-source-literal-parity", "fail",
                     f"Cannot read literal reference source: {exc}", target)
    if not isinstance(current, list) or len(current) != len(frozen):
        return issue("reference-source-literal-parity", "fail",
                     f"Expected {len(frozen)} ordered source entries, got "
                     f"{len(current) if isinstance(current, list) else type(current).__name__}", target)
    if frozen[11].get("name") != "CKNChallenge.NSEData":
        return issue("reference-source-literal-parity", "fail",
                     "Pinned reference selection 11 is no longer NSEData", target)
    anchor = 'tex "Navier–Stokes data", '
    if not frozen[11].get("source", "").startswith('@[' + anchor):
        return issue("reference-source-literal-parity", "fail",
                     "Pinned NSEData source lacks the reviewed selection anchor", target)
    differences = []
    for index, (new, old) in enumerate(zip(current, frozen)):
        expected_source = (old["source"].replace(anchor, "", 1)
                           if index == 11 else old.get("source"))
        if new.get("name") != old.get("name"):
            differences.append(f"{index}: declaration identity changed")
        for key in ("source", "writtenAs", "label", "doc", "fields"):
            expected_value = expected_source if key == "source" else old.get(key)
            if new.get(key) != expected_value:
                differences.append(f"{index}:{old['name']} {key}")
        line_shift = 1 if index > 11 else 0
        for key in ("line", "endLine"):
            expected_line = old.get(key)
            if isinstance(expected_line, int):
                expected_line += line_shift
            if new.get(key) != expected_line:
                differences.append(f"{index}:{old['name']} {key}")
    return issue("reference-source-literal-parity", "fail" if differences else "pass",
                 "; ".join(differences[:12]) if differences else
                 "All 31 source slices and Written as previews agree; only the pinned "
                 "NSEData selection moves and 19 later line pairs shift by one", target)


def _scope_labels(logical: Any) -> list[str]:
    labels: list[str] = []
    while isinstance(logical, dict) and logical.get("kind") == "scope":
        label = logical.get("label")
        labels.append("Assume that" if label == "If" else label)
        logical = logical.get("body")
    return labels


def _compare_scope_translation(legacy: dict | Path, plan: dict,
                               target: str) -> tuple[dict | None, int]:
    """Check an actual legacy logical tree reaches the consumed plan in order."""
    old = (iter_json_array(legacy, "declarations") if isinstance(legacy, Path)
           else legacy.get("declarations", []))
    new = _plan_declarations(plan)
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


def _migration_fidelity(rows: list[dict], target: str) -> dict:
    """Require independent source, formal, visible and consumer evidence.

    The historical whole-entry JSON hash is a wire-format diagnostic. A new
    typed contract may add identity, source spans and logical structure while
    retaining the same mathematics. This gate does not use that whole-entry
    hash as a proxy for equality. It does require every captured old visible
    string, old logical hash where one exists, full CKN body when captured,
    exact Lean declaration inventory, pinned source and both consumed traces.
    """
    gate = "legacy-migration-fidelity"
    required = ("legacy-visible-text", "frozen-definition-bodies",
                "navier-mixed-error-fallback",
                "plan-contract", "selection-coverage", "document-inventory",
                "declaration-order", "source-semantics", "source-provenance",
                "renderer-trace")
    if target == "ckn-reference":
        required += ("reference-source-literal-parity",)
    by_gate: dict[str, list[dict]] = {}
    for row in rows:
        by_gate.setdefault(row["gate"], []).append(row)
    problems: list[str] = []
    blocked: list[str] = []
    for name in required:
        matches = by_gate.get(name, [])
        if len(matches) != 1:
            blocked.append(f"{name} missing or repeated")
        elif matches[0]["status"] == "fail":
            problems.append(f"{name}: {matches[0]['detail']}")
        elif matches[0]["status"] != "pass":
            blocked.append(name)
    for row in by_gate.get("nested-scope-parity", []):
        if row["status"] == "fail":
            problems.append(f"nested-scope-parity: {row['detail']}")
    for row in by_gate.get("plan-export", []):
        if row["status"] == "fail":
            problems.append(f"plan-export: {row['detail']}")
    wire = by_gate.get("legacy-wire-diagnostic", [])
    old_logical = sum(entry.get("logicalPresentationSha256") is not None
                      for entry in snapshot(target)["entries"])
    if len(wire) != 1:
        blocked.append("old logical-tree audit missing")
    else:
        if wire[0].get("logicalMismatchCount", old_logical) != 0 or \
                wire[0].get("logicalOldHashMatches") != old_logical:
            problems.append(f"old logical-tree hashes: "
                            f"{wire[0].get('logicalOldHashMatches', 0)}/{old_logical} exact")
    # A trace alone is insufficient if one of the promised artifacts is
    # missing or malformed. Require the actual TeX, PDF and HTML signatures.
    outputs = by_gate.get("generated-output", [])
    if len(outputs) != 4:
        blocked.append(f"generated artifacts {len(outputs)}/4")
    else:
        for row in outputs:
            if row["status"] == "fail":
                problems.append(f"generated-output: {row['detail']}")
            elif row["status"] != "pass":
                blocked.append(row["detail"])
    status = "fail" if problems else "blocked" if blocked else "pass"
    detail = ("; ".join((problems + blocked)[:12]) if problems or blocked else
              f"Captured text, {old_logical} old logical trees, exact Lean inventory, "
              "verified source spans and both renderer traces agree")
    result = issue(gate, status, detail, target)
    result["oldLogicalTreesChecked"] = old_logical
    result["limitations"] = ("Only CKN pretty mode has a full pinned old definition-body JSON; "
                             "other targets use the frozen root/field snapshot, source, "
                             "kernel and rendered-consumer evidence. Whole-entry old-wire "
                             "hashes are reported separately as diagnostics.")
    return result


def check_generated(output_root: Path) -> list[dict]:
    results: list[dict] = []
    nested_scope_count = 0
    for target in TARGETS:
        target_start = len(results)
        folder = output_root / target
        legacy = folder / "legacy.json"
        if not legacy.is_file():
            results.append(issue("legacy-export", "blocked", f"Missing {legacy}", target))
        elif not legacy.stat().st_size:
            results.append(issue("legacy-export", "fail", f"Empty {legacy}", target))
        else:
            try:
                results.extend(_compare_legacy(legacy, target))
                results.append(_compare_frozen_bodies(legacy, target))
                results.append(_compare_named_fallback(legacy, target))
                if target == "ckn-reference":
                    results.append(_compare_reference_literal(legacy))
            except (KeyError, TypeError, ValueError, AttributeError, IndexError) as exc:
                results.append(issue("legacy-visible-text", "fail",
                                     f"Malformed legacy export: {type(exc).__name__}: {exc}", target))
        plan_path = folder / "plan.json"
        if not plan_path.is_file():
            results.append(issue("plan-export", "blocked", f"Missing {plan_path}", target))
            results.append(_migration_fidelity(results[target_start:], target))
            continue
        try:
            plan = read_json(plan_path)
        except (json.JSONDecodeError, UnicodeDecodeError) as exc:
            results.append(issue("plan-export", "fail", f"Invalid JSON: {exc}", target))
            results.append(_migration_fidelity(results[target_start:], target))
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
        if legacy.is_file() and legacy.stat().st_size:
            try:
                scope_result, checked = _compare_scope_translation(legacy, plan, target)
                nested_scope_count += checked
                if scope_result is not None:
                    results.append(scope_result)
            except (KeyError, TypeError, ValueError, AttributeError, IndexError) as exc:
                results.append(issue("nested-scope-parity", "fail",
                                     f"Malformed legacy export: {type(exc).__name__}: {exc}", target))
        try:
            results.append(_compare_traces(folder, target, len(snapshot(target)["entries"])))
        except (KeyError, TypeError, ValueError, AttributeError, IndexError) as exc:
            results.append(issue("renderer-trace", "fail",
                                 f"Malformed renderer trace: {type(exc).__name__}: {exc}", target))
        results.append(_migration_fidelity(results[target_start:], target))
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
