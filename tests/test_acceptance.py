"""Regression tests for the independent corpus acceptance gates."""
from __future__ import annotations

from copy import deepcopy
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from tests.support.acceptance import (
    CORPUS,
    MANIFEST,
    REVIEWED_NAVIER_FIELDS,
    ROOT,
    TARGETS,
    _canonical_digest,
    _comma_break_only,
    _compare_coverage,
    _compare_frozen_bodies,
    _compare_legacy,
    _compare_named_fallback,
    _compare_navier_corrected_lambda,
    _compare_parent_alias,
    _compare_reference_literal,
    _compare_scope_translation,
    _migration_fidelity,
    _migration_span_matches,
    _paired_parenthesis_layout_only,
    _physical_break_only,
    _plan_declarations,
    _premise_equivalent,
    _reviewed_ckn_inherited_field,
    _reviewed_coarse_field,
    _reviewed_coarse_normed_phrase,
    _reviewed_coarse_root,
    _reviewed_field_pair,
    _reviewed_kdv_parent_alias,
    _reviewed_navier_field,
    _reviewed_navier_typed_field,
    _reviewed_root_pair,
    _scope_semantic_errors,
    _source_integrity,
    _strip_product_hints,
    check_generated,
    digest,
    file_digest,
    issue,
    iter_json_array,
    manifest_rows,
    read_json,
    snapshot,
)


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
        attached = [{"kind": "section", "children": [
            {"kind": "attachedDeclarations", "owner": first,
             "attachments": [{"caption": "Underlying structure", "declaration": second}]}]}]
        for version in (4, 5, 6):
            self.assertEqual(_plan_declarations({"contractVersion": version, "blocks": attached}),
                             [first, second])
            with self.assertRaisesRegex(ValueError, "must not duplicate"):
                _plan_declarations({"contractVersion": version, "blocks": attached,
                                    "declarations": [first, second]})
        with self.assertRaisesRegex(ValueError, "attachment"):
            _plan_declarations({"contractVersion": 6, "blocks": [
                {"kind": "attachedDeclarations", "owner": first, "attachments": [{}]}]})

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

    def test_exact_review_requires_text_source_and_typed_expression(self) -> None:
        declaration = {"name": "Example.Record", "leanType": "Type",
                       "sourceSpan": {"file": "Example.lean", "text": "field : Fin 3 → ℝ"}}
        field = {"name": "field", "id": "Example.Record.field",
                 "type": {"kind": "arrow", "tex": r"\{0,\ldots,2\}\to\mathbb R",
                          "sourceConstant": "Fin"}}
        old, new = r"[3]\to\mathbb R", r"\{0,\ldots,2\}\to\mathbb R"
        row = {"fieldId": field["id"],
               "sourceSpanSha256": _canonical_digest(declaration["sourceSpan"]),
               "declarationLeanTypeSha256": _canonical_digest(declaration["leanType"]),
               "typedFieldSha256": _canonical_digest(field["type"]),
               "pairs": {"typeTex": {"oldSha256": digest(old.encode()),
                                     "newSha256": digest(new.encode())}}}
        ledger = {"fields": {(0, declaration["name"], 0, field["name"]): row}}
        reviewed = lambda d, f, text: _reviewed_field_pair(
            ledger, 0, d, 0, f, "typeTex", old, text)
        self.assertTrue(reviewed(declaration, field, new))
        self.assertFalse(reviewed(declaration, field, new.replace("2", "3")))
        changed = deepcopy(declaration)
        changed["sourceSpan"]["text"] = "field : Fin 4 → ℝ"
        self.assertFalse(reviewed(changed, field, new))
        changed = deepcopy(field)
        changed["type"]["sourceConstant"] = "Finset.Icc"
        self.assertFalse(reviewed(declaration, changed, new))
        changed = deepcopy(declaration)
        changed["leanType"] = "Prop"
        self.assertFalse(reviewed(changed, field, new))
        declaration["type"] = {"kind": "arrow", "tex": new,
                               "sourceConstant": "Fin"}
        root_row = {"sourceSpanSha256": _canonical_digest(declaration["sourceSpan"]),
                    "declarationLeanTypeSha256": _canonical_digest(declaration["leanType"]),
                    "typedRootSha256": _canonical_digest(declaration["type"]),
                    "oldSha256": digest(old.encode()), "newSha256": digest(new.encode())}
        root_ledger = {"roots": {(0, declaration["name"], "typeTex"): root_row}}
        self.assertTrue(_reviewed_root_pair(root_ledger, 0, declaration, "typeTex", old, new))
        changed = deepcopy(declaration)
        changed["type"]["sourceConstant"] = "Finset.Icc"
        self.assertFalse(_reviewed_root_pair(root_ledger, 0, changed, "typeTex", old, new))
        self.assertFalse(_reviewed_root_pair(root_ledger, 0, declaration, "typeTex", old,
                                              new.replace("2", "3")))

    def test_ckn_inherited_field_review_changes_only_the_named_view(self) -> None:
        owner = "CKNChallenge.LocalWeakNSESolution"
        self.assertTrue(_reviewed_ckn_inherited_field(
            owner, "energyRegularity", "typeTex",
            r"\mathsf{Energy}_{q}(\mathit{toNSEData};U\times J)",
            r"\mathsf{Energy}_{q}((u,D_xu,p,f);U\times J)"))
        self.assertTrue(_reviewed_ckn_inherited_field(
            owner, "toNSEData", "bindingTex",
            r"\mathit{toNSEData} : \mathsf{Data}(\Omega, I)",
            r"(u,D_xu,p,f) : \mathsf{Data}(\Omega,\allowbreak I)"))
        self.assertFalse(_reviewed_ckn_inherited_field(
            owner, "energyRegularity", "typeTex",
            r"\mathsf{Energy}_{q}(\mathit{toNSEData};U\times J)",
            r"\mathsf{Energy}_{q}((u,D_xu,p,f);U\times K)"))
        self.assertFalse(_reviewed_ckn_inherited_field(
            "CKNChallenge.Other", "toNSEData", "nameTex",
            r"\mathit{toNSEData}", "(u,D_xu,p,f)"))

    def test_independent_ckn_constructor_audit_is_required_for_fidelity(self) -> None:
        rows = [{"gate": name, "status": "pass", "detail": "fixture"}
                for name in ("legacy-visible-text", "frozen-definition-bodies",
                             "navier-mixed-error-fallback", "plan-contract",
                             "selection-coverage", "document-inventory", "declaration-order",
                             "source-semantics", "source-provenance", "renderer-trace")]
        rows += [{"gate": "generated-output", "status": "pass", "detail": "fixture"} for _ in range(4)]
        rows.append({"gate": "legacy-wire-diagnostic", "status": "pass", "detail": "fixture",
                     "logicalMismatchCount": 0,
                     "logicalOldHashMatches": sum(x.get("logicalPresentationSha256") is not None
                                                   for x in snapshot("ckn-expressions")["entries"])})
        self.assertEqual(_migration_fidelity(rows, "ckn-expressions")["status"], "blocked")
        rows.append({"gate": "ckn-inheritance", "status": "fail", "detail": "lost parent proof"})
        self.assertEqual(_migration_fidelity(rows, "ckn-expressions")["status"], "fail")

    def test_visual_review_cannot_certify_changed_artifacts_or_partial_pages(self) -> None:
        spec = importlib.util.spec_from_file_location("leanprint_validator_under_test",
                                                    ROOT / "scripts/validate.py")
        self.assertIsNotNone(spec)
        self.assertIsNotNone(spec.loader)
        validate = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(validate)

        with tempfile.TemporaryDirectory(prefix="leanprint-visual-review-") as temporary:
            root = Path(temporary)
            folder = root / "targets/mini"
            folder.mkdir(parents=True)
            pdf = folder / "document.pdf"
            html = folder / "document.html"
            screenshot = root / "review.png"
            pdf.write_bytes(b"%PDF-1.7\nsynthetic review boundary\n%%EOF")
            html.write_text("<html><body>first</body></html>", encoding="utf-8")
            screenshot.write_bytes(b"\x89PNG\r\n\x1a\nsynthetic screenshot")
            pdf_view = {"path": str(screenshot), "sha256": file_digest(screenshot),
                        "sourcePdfSha256": file_digest(pdf), "inspected": True,
                        "pageCount": 1, "rasterPages": [
                            {"page": 1, "path": str(screenshot), "sha256": file_digest(screenshot)}],
                        "inspectedPages": [1], "finding": "Page is readable"}
            html_view = {"path": str(screenshot), "sha256": file_digest(screenshot),
                         "sourceHtmlSha256": file_digest(html), "inspected": True,
                         "inspection": "Viewport is readable"}
            entry = {"status": "pass", "pdf": pdf_view,
                     "htmlNarrow": html_view.copy(), "htmlWide": html_view.copy()}
            review_path = root / "visual-review.json"
            def check() -> dict:
                review_path.write_text(json.dumps({"targets": {"mini": entry}}), encoding="utf-8")
                with patch.object(validate, "_pdf_page_count", return_value=1):
                    return validate.visual_review_gate(review_path, ("mini",), root / "targets")
            self.assertEqual(check()["status"], "pass")
            html.write_text("<html><body>changed</body></html>", encoding="utf-8")
            self.assertIn("stale document.html", check()["detail"])
            for view in (entry["htmlNarrow"], entry["htmlWide"]):
                view["sourceHtmlSha256"] = file_digest(html)
            pdf.write_bytes(pdf.read_bytes() + b" changed")
            self.assertIn("stale document.pdf", check()["detail"])
            pdf_view["sourcePdfSha256"] = file_digest(pdf)
            screenshot.write_bytes(screenshot.read_bytes() + b" changed")
            self.assertIn("screenshot hash differs", check()["detail"])
            screenshot_hash = file_digest(screenshot)
            pdf_view["sha256"] = screenshot_hash
            pdf_view["rasterPages"][0]["sha256"] = screenshot_hash
            for view in (entry["htmlNarrow"], entry["htmlWide"]):
                view["sha256"] = screenshot_hash
            pdf_view["inspectedPages"] = []
            self.assertIn("not every PDF page was inspected", check()["detail"])
            pdf_view["inspectedPages"] = [1]
            entry["htmlNarrow"]["bottomScreenshot"] = str(screenshot)
            entry["htmlNarrow"]["bottomScreenshotSha256"] = "0" * 64
            self.assertIn("bottom screenshot hash differs", check()["detail"])
            entry["htmlNarrow"].pop("bottomScreenshot")
            entry["htmlNarrow"].pop("bottomScreenshotSha256")
            entry["htmlNarrow"]["iotaScreenshots"] = [
                {"declarationId": "probe.iota", "path": str(screenshot), "sha256": "0" * 64}]
            self.assertIn("iota screenshot hash differs", check()["detail"])
            entry["htmlNarrow"].pop("iotaScreenshots")
            folder.rename(root / "targets/navier-stokes")
            def check_navier() -> dict:
                review_path.write_text(json.dumps({"targets": {"navier-stokes": entry}}),
                                       encoding="utf-8")
                with patch.object(validate, "_pdf_page_count", return_value=1):
                    return validate.visual_review_gate(
                        review_path, ("navier-stokes",), root / "targets")
            self.assertIn("lacks the two reviewed ι fallbacks", check_navier()["detail"])
            for view in (entry["htmlNarrow"], entry["htmlWide"]):
                view["iotaScreenshots"] = [
                    {"declarationId": name, "path": str(screenshot), "sha256": screenshot_hash}
                    for name in ("probe.iota-left", "probe.iota-right")]
            self.assertEqual(check_navier()["status"], "pass")
            (root / "targets/navier-stokes").rename(root / "targets/coarse-de-giorgi")
            for view in (entry["htmlNarrow"], entry["htmlWide"]):
                view.pop("iotaScreenshots")
            def check_coarse() -> dict:
                review_path.write_text(json.dumps({"targets": {"coarse-de-giorgi": entry}}),
                                       encoding="utf-8")
                with patch.object(validate, "_pdf_page_count", return_value=1):
                    return validate.visual_review_gate(
                        review_path, ("coarse-de-giorgi",), root / "targets")
            self.assertIn("lacks the two reviewed set-builder regions",
                          check_coarse()["detail"])
            for view in (entry["htmlNarrow"], entry["htmlWide"]):
                view["setBuilderScreenshots"] = [
                    {"declarationId": name, "path": str(screenshot), "sha256": screenshot_hash}
                    for name in ("probe.weighted-solutions", "probe.weighted-subsolutions")]
            self.assertEqual(check_coarse()["status"], "pass")
            entry["htmlWide"]["setBuilderScreenshots"][1]["sha256"] = "0" * 64
            self.assertIn("set-builder screenshot hash differs", check_coarse()["detail"])

    def test_reproducibility_oracle_rejects_partial_or_changed_runs(self) -> None:
        spec = importlib.util.spec_from_file_location("leanprint_repro_under_test",
                                                    ROOT / "scripts/compare_runs.py")
        self.assertIsNotNone(spec)
        self.assertIsNotNone(spec.loader)
        oracle = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(oracle)
        targets = {}
        for name, source in oracle.REQUIRED_TARGETS.items():
            targets[name] = {
                "mode": "fresh-source", "status": "pass",
                "source": source.relative_to(ROOT).as_posix(),
                "sourceSha256": file_digest(source),
                "commands": [["lean", "run", name]],
                "sourceModuleFingerprints": {"LeanPrint.Compile": "a" * 64},
                "sourceMigrations": [],
                "coverage": {"version": 1}, "diagnostics": {"version": 1},
                "artifacts": {artifact: {"bytes": 32,
                                        "sha256": digest(f"{name}/{artifact}".encode())}
                              for artifact in oracle.ARTIFACTS},
            }
        first = {"mode": "fresh-source", "toolchain": (ROOT / "lean-toolchain").read_text().strip(),
                 "corpusManifestSha256": file_digest(MANIFEST), "targets": targets}
        self.assertEqual(oracle.compare(first, deepcopy(first))["status"], "pass")
        self.assertEqual(oracle.compare([], first)["status"], "fail")
        second = deepcopy(first)
        del second["targets"]["navier-stokes"]
        self.assertEqual(oracle.compare(first, second)["status"], "fail")
        second = deepcopy(first)
        second["targets"]["navier-stokes"]["sourceModuleFingerprints"]["LeanPrint.Compile"] = "b" * 64
        self.assertEqual(oracle.compare(first, second)["status"], "fail")
        second = deepcopy(first)
        second["targets"]["navier-stokes"]["artifacts"]["document.pdf"]["bytes"] = 0
        self.assertEqual(oracle.compare(first, second)["status"], "fail")
        second = deepcopy(first)
        second["targets"]["navier-stokes"]["sourceMigrations"] = [{"generatorSha256": "c" * 64}]
        self.assertEqual(oracle.compare(first, second)["status"], "fail")
        second = deepcopy(first)
        second["corpusManifestSha256"] = "0" * 64
        self.assertEqual(oracle.compare(first, second)["status"], "fail")

    def test_a20_requires_the_current_artifact_bytes(self) -> None:
        validator_spec = importlib.util.spec_from_file_location(
            "leanprint_validator_a20_under_test", ROOT / "scripts/validate.py")
        oracle_spec = importlib.util.spec_from_file_location(
            "leanprint_repro_a20_under_test", ROOT / "scripts/compare_runs.py")
        self.assertIsNotNone(validator_spec)
        self.assertIsNotNone(validator_spec.loader)
        self.assertIsNotNone(oracle_spec)
        self.assertIsNotNone(oracle_spec.loader)
        validate = importlib.util.module_from_spec(validator_spec)
        oracle = importlib.util.module_from_spec(oracle_spec)
        validator_spec.loader.exec_module(validate)
        oracle_spec.loader.exec_module(oracle)

        with tempfile.TemporaryDirectory(prefix="leanprint-a20-oracle-") as temporary:
            root = Path(temporary)
            output_root = root / "targets"
            targets = {}
            for name, source in oracle.REQUIRED_TARGETS.items():
                artifacts = {}
                for artifact in oracle.ARTIFACTS:
                    path = output_root / name / artifact
                    path.parent.mkdir(parents=True, exist_ok=True)
                    path.write_bytes(f"{name}/{artifact}\n".encode())
                    artifacts[artifact] = {"bytes": path.stat().st_size,
                                           "sha256": file_digest(path)}
                targets[name] = {
                    "mode": "fresh-source", "status": "pass",
                    "source": source.relative_to(ROOT).as_posix(),
                    "sourceSha256": file_digest(source),
                    "commands": [["lean", "run", name]],
                    "sourceModuleFingerprints": {"LeanPrint.Compile": "a" * 64},
                    "sourceMigrations": [], "coverage": {"version": 1},
                    "diagnostics": {"version": 1}, "artifacts": artifacts,
                }
            run = {
                "mode": "fresh-source",
                "toolchain": (ROOT / "lean-toolchain").read_text().strip(),
                "corpusManifestSha256": file_digest(MANIFEST), "targets": targets,
            }
            first_path, second_path = root / "first.json", root / "second.json"
            for path in (first_path, second_path):
                path.write_text(json.dumps(run), encoding="utf-8")
            result = oracle.compare(run, deepcopy(run))
            self.assertEqual(result["status"], "pass")
            result["runs"] = [str(first_path), str(second_path)]
            report_path = root / "reproducibility.json"
            report_path.write_text(json.dumps(result), encoding="utf-8")
            def check() -> dict:
                return validate.reproducibility_gate(
                    output_root, report_path, (first_path, second_path))
            self.assertEqual(check()["status"], "pass")
            changed = output_root / "navier-stokes/document.pdf"
            changed.write_bytes(changed.read_bytes() + b"changed")
            self.assertIn("Current navier-stokes/document.pdf differs", check()["detail"])
            changed.write_bytes(b"navier-stokes/document.pdf\n")
            result["targets"]["navier-stokes"]["status"] = "fail"
            report_path.write_text(json.dumps(result), encoding="utf-8")
            self.assertIn("Comparator result is stale", check()["detail"])

    def test_comma_break_review_preserves_the_entire_math_stream(self) -> None:
        self.assertTrue(_comma_break_only(r"F(x, y)=G(x, y)",
                                          r"F(x,\allowbreak y)=G(x,\allowbreak y)"))
        self.assertFalse(_comma_break_only(r"F(x, y)", r"F(x,\allowbreak z)"))
        self.assertFalse(_comma_break_only(r"F(x, y)", r"F(x, y)\allowbreak"))
        self.assertFalse(_comma_break_only(r"F(x, y)", r"F(x,\allowbreak y)+1"))

    def test_product_break_review_preserves_operators_and_operands(self) -> None:
        old = r"a \cdot b + c \cdot d, e"
        self.assertTrue(_physical_break_only(
            old, r"a \cdot\allowbreak\; b + c \cdot\allowbreak\; d,\allowbreak e"))
        self.assertFalse(_physical_break_only(old,
                         r"a \cdot\allowbreak\; z + c \cdot d, e"))
        self.assertFalse(_physical_break_only(old,
                         r"a +\allowbreak\; b + c \cdot d, e"))
        self.assertFalse(_physical_break_only(old,
                         r"a \cdot\allowbreak b + c \cdot d, e"))
        self.assertFalse(_physical_break_only(old,
                         r"a \cdot \allowbreak\; b + c \cdot d, e"))
        self.assertFalse(_physical_break_only(old,
                         r"a \cdot\allowbreak\; b - c \cdot d, e"))
        self.assertFalse(_physical_break_only(r"\cdots + x",
                         r"\cdot\allowbreak\;s + x"))
        self.assertIsNone(_strip_product_hints(r"\cdot\allowbreak\;s + x"))
        self.assertEqual(_strip_product_hints(r"a\cdot\allowbreak\; b"),
                         r"a\cdot b")

    def test_coarse_delimiter_layout_preserves_glyphs_and_grouping(self) -> None:
        target = "coarse-de-giorgi"
        declaration = "AnalysisDefsTargets.CoarseDeGiorgi.IsWeightedSobolevApproximation"
        field = "locallyL1Convergent"
        old = r"\left(x+y\right)"
        def reviewed(new: str) -> bool:
            return _reviewed_coarse_field(target, declaration, field,
                                          "typeTex", old, new)
        self.assertTrue(reviewed(r"\Bigl(x+y\Bigr)"))
        self.assertFalse(reviewed(r"\Bigl(x-y\Bigr)"))
        self.assertFalse(reviewed(r"\Bigl[x+y\Bigr]"))
        self.assertFalse(reviewed(r"\Bigl(y+x\Bigr)"))

    def test_paired_parenthesis_layout_rejects_math_or_pair_changes(self) -> None:
        old = r"\left(a \cdot b, c + \left(d\right)\right)"
        self.assertTrue(_paired_parenthesis_layout_only(
            old, r"\Bigl(a \cdot\allowbreak\; b,\allowbreak c + "
                 r"\Bigl(d\Bigr)\Bigr)"))
        self.assertFalse(_paired_parenthesis_layout_only(
            old, r"\Bigl(a \cdot b, c + \Bigl(d\right)\Bigr)"))
        self.assertFalse(_paired_parenthesis_layout_only(
            old, r"\Bigl[a \cdot b, c + \Bigl(d\Bigr)\Bigr]"))
        self.assertFalse(_paired_parenthesis_layout_only(
            old, r"\Bigl(a + b, c + \Bigl(d\Bigr)\Bigr)"))
        self.assertFalse(_paired_parenthesis_layout_only(
            old, r"\Bigl(a \cdot b, c + \Bigl(d\Bigr)"))

    def test_coarse_normed_phrase_preserves_the_typed_class(self) -> None:
        old = (r"(F\text{ is a normed }\mathbb R\text{-vector space}"
               r" \to P(F))")
        expected = (r"((F\text{ is a normed vector space over }\mathbb R)"
                    r" \to P(F))")
        def reviewed(new: str) -> bool:
            return _reviewed_coarse_normed_phrase(
                "coarse-de-giorgi", "AnalysisDefs.Analysis.scalarTestNegativeSobolevSize",
                old, new)
        self.assertTrue(reviewed(expected))
        self.assertFalse(reviewed(expected.replace(r"\mathbb R", r"\mathbb C")))
        self.assertFalse(reviewed(expected.replace("P(F)", "Q(F)")))
        self.assertFalse(reviewed(expected.replace("space over }", "space on }")))

    def test_kdv_authored_parent_alias_is_exact_and_plan_gated(self) -> None:
        declaration = "AnalysisDefsTargets.KdV.H1Solution"
        old = r"\mathit{regularity} : (u,D_xu)\text{ has }H^1\text{ regularity}"
        new = r"\mathit{regularity} : \mathit{data}\text{ has }H^1\text{ regularity}"
        reviewed = lambda value, plan=True: _reviewed_kdv_parent_alias(
            declaration, "regularity", "bindingTex", old, value, plan)
        self.assertTrue(reviewed(new))
        self.assertFalse(reviewed(new, False))
        self.assertFalse(reviewed(new.replace("H^1", "H^2")))
        self.assertFalse(_reviewed_kdv_parent_alias(
            declaration, "toKdVData", "typeTex", old, new, True))
        receiver = {"tex": r"\mathit{data}", "references": ["parent-id"],
                    "fragments": [{"kind": "reference", "target": {"bindingId": "parent-id"},
                                   "children": [{"kind": "text", "tex": r"\mathit{data}"}]}]}
        plan = {"contractVersion": 6, "blocks": [{"kind": "declaration", "value": {
            "name": declaration,
            "parents": [{"name": "AnalysisDefsTargets.KdV.KdVData", "fields": [],
                         "components": {"tex": "(u,D_xu)"}, "receiver": receiver}],
            "logicalEvidence": {"parents": [{"fields": [
                {"name": name} for name in ("u", "Dxu", "weakDerivative")]}],
                "fields": [{"name": "toKdVData", "parent": True, "binderId": "parent-id"}]},
            "fields": [{"name": "regularity", "body": {"kind": "formula", "expr": {
                "tex": r"\mathit{data}\text{ has }H^1\text{ regularity}"}}}]}}]}
        self.assertEqual(_compare_parent_alias(plan, "kdv-targets")["status"], "pass")
        for key in ("receiver", "references", "fragments"):
            changed = deepcopy(plan)
            parent = changed["blocks"][0]["value"]["parents"][0]
            (parent if key == "receiver" else parent["receiver"]).pop(key)
            self.assertEqual(_compare_parent_alias(changed, "kdv-targets")["status"], "fail")
        changed = deepcopy(plan)
        changed["blocks"][0]["value"]["parents"][0]["receiver"]["references"] = ["other-parent"]
        self.assertEqual(_compare_parent_alias(changed, "kdv-targets")["status"], "fail")

    def test_coarse_combined_typed_marker_and_layout_is_exact(self) -> None:
        target = "coarse-de-giorgi-mathlib"
        declaration = "AnalysisDefsTargets.CoarseDeGiorgiMathlib.localBoundednessLpLq"
        old = snapshot(target)["entries"][38]["typeTex"]
        expected = old.replace("d - 1", r"{d}_{(\mathbb R)} - 1").replace(
            r"\left(", r"\Bigl(").replace(r"\right)", r"\Bigr)").replace(
                r"\cdot ", r"\cdot\allowbreak\; ")
        reviewed = lambda value: _reviewed_coarse_root(target, declaration, old, value)
        self.assertTrue(reviewed(expected))
        self.assertFalse(reviewed(expected.replace(r"\frac{2}", r"\frac{3}")))
        self.assertFalse(reviewed(expected.replace(r"\Bigl(", r"\Bigl[", 1)))
        self.assertFalse(reviewed(expected.replace(r"{d}_{(\mathbb R)}",
                                                   r"{d}_{(\mathbb C)}", 1)))
        polynomial = "AnalysisDefsTargets.CoarseDeGiorgiMathlib.PolynomialSharpnessFamily"
        old_field = snapshot(target)["entries"][52]["fields"][8]["typeTex"]
        expected_field = old_field.replace("d - 1", r"{d}_{(\mathbb R)} - 1").replace(
            r"\left(", r"\Bigl(").replace(r"\right)", r"\Bigr)").replace(
                r"\cdot ", r"\cdot\allowbreak\; ")
        field_reviewed = lambda value: _reviewed_coarse_field(
            target, polynomial, "subcriticalPowerDivergence", "typeTex",
            old_field, value)
        self.assertTrue(field_reviewed(expected_field))
        self.assertFalse(field_reviewed(expected_field.replace(r"\nu <", r"\nu >")))
        self.assertFalse(field_reviewed(expected_field.replace(r"\Bigr)", r"\Bigr]", 1)))

    def test_navier_named_source_corrections_compose_only_with_physical_hints(self) -> None:
        cone = "NavierStokes.PrimaryRepresentatives.ReferenceCone"
        old = r"0 < 2 \cdot F \cdot g_{x} + \lVert g\rVert^{2}"
        new = (r"0 < 2 \cdot\allowbreak\; F \cdot\allowbreak\; g_{0}"
               r" + \lVert g\rVert^{2}")
        reviewed = lambda value: _reviewed_navier_field(
            cone, "opening_pos", "typeTex", old, value)
        self.assertTrue(reviewed(new))
        self.assertFalse(reviewed(new.replace("g_{0}", "g_{x}")))
        self.assertFalse(reviewed(new.replace(r"\cdot", "+", 1)))
        self.assertFalse(reviewed(new.replace(r"\lVert g\rVert^{2}",
                                              r"\lVert g\rVert^{3}")))
        old_width = r"2 \cdot \delta < \log\left(\frac{41}{40}\right)"
        new_width = (r"2 \cdot\allowbreak\; \delta < "
                     r"\log\left({\frac{41}{40}}_{(\mathbb R)}\right)")
        declaration = {
            "name": "NavierStokes.ReferenceUniformStocks.Choice",
            "sourceSpan": {"text": "δ_lt : 2*δ < rampLimit"},
        }
        field = {"name": "δ_lt"}
        width_reviewed = lambda value: _reviewed_navier_typed_field(
            declaration, field, old_width, value)
        self.assertTrue(width_reviewed(new_width))
        self.assertFalse(width_reviewed(new_width.replace("41", "42")))
        self.assertFalse(width_reviewed(new_width.replace(r"\mathbb R", r"\mathbb C")))

    def test_navier_corrected_lambda_requires_visible_body_and_source_links(self) -> None:
        source = ("noncomputable def corrected (a : WaveCoefficients D) (s : StripData D)\n"
                  "    (d : GraphDirections D) (ψ : ℕ → D → ℝ) : WaveCoefficients D :=\n"
                  "  (a.withCutoff ψ).addAmplitude ((a.withCutoff ψ).curlCorrection s d)")
        tex = (r"\mathit{amplitude}:=(n : \mathbb{N}, x : D) \mapsto "
               r"\mathit{amplitude}(a_{\psi}(a,\allowbreak \psi))(n,\allowbreak x) + "
               r"r_{\mathrm{curl}}(a_{\psi}(a,\allowbreak \psi),\allowbreak s,"
               r"\allowbreak d,\allowbreak n,\allowbreak x)")
        reference = lambda suffix: {"kind": "reference", "target": {
            "declaration": "NavierStokes.LinearWaveBounds.WaveCoefficients." + suffix},
            "children": []}
        rhs = {"tex": tex, "leanFallback": None, "fragments": [
            reference("withCutoff"), reference("amplitude"), reference("curlCorrection")]}
        declaration = {"name": "NavierStokes.LinearWaveBounds.WaveCoefficients.corrected",
                       "source": {"text": source},
                       "displayBody": {"expr": {"equation": {"rhs": rhs}}}}
        plan = {"contractVersion": 2,
                "blocks": [{"kind": "declaration", "value": declaration}]}
        self.assertEqual(_compare_navier_corrected_lambda(plan)["status"], "pass")
        split = deepcopy(plan)
        split_rhs = split["blocks"][0]["value"]["displayBody"]["expr"]["equation"]["rhs"]
        split_rhs["tex"] = tex.replace(r"\mathit{amplitude}:=(n",
                                       r"\mathit{amplitude}:=\\&\quad (n")
        self.assertEqual(_compare_navier_corrected_lambda(split)["status"], "pass")
        split_rhs["tex"] = split_rhs["tex"].replace(r"\mapsto", r"\to")
        self.assertEqual(_compare_navier_corrected_lambda(split)["status"], "fail")
        changed = deepcopy(plan)
        changed_rhs = changed["blocks"][0]["value"]["displayBody"]["expr"]["equation"]["rhs"]
        changed_rhs["tex"] = changed_rhs["tex"].replace(r"\mapsto", "")
        self.assertEqual(_compare_navier_corrected_lambda(changed)["status"], "fail")
        changed_rhs["tex"] = tex.replace(" + r_", " - r_")
        self.assertEqual(_compare_navier_corrected_lambda(changed)["status"], "fail")
        changed_rhs["tex"] = tex
        changed_rhs["fragments"].pop()
        self.assertEqual(_compare_navier_corrected_lambda(changed)["status"], "fail")

    def test_scope_translation_includes_prop_definitions_and_proof_fields(self) -> None:
        old_scope = {"kind": "scope", "label": "For every",
                     "bindings": [{"id": "x", "bindingTex": "x : X"}],
                     "body": {"kind": "formula", "expr": {"tex": "P(x)"}}}
        shown_scope = {"kind": "scope", "label": "For every",
                       "bindings": [{"id": "x", "tex": "x : X"}],
                       "body": {"kind": "formula", "expr": {"tex": "P(x)"}}}
        legacy = {"declarations": [
            {"name": "statement", "kind": "definition",
             "definition": {"isProp": True, "body": {"logical": old_scope}}},
            {"name": "record", "kind": "structure", "fields": [
                {"name": "condition", "isProp": True, "type": {"logical": old_scope}},
                {"name": "function", "isProp": False, "type": {"logical": old_scope}}]}]}
        plan = {"contractVersion": 3, "blocks": [
            {"kind": "declaration", "value": {
                "name": "statement", "displayBody": shown_scope}},
            {"kind": "declaration", "value": {"name": "record", "fields": [
                {"name": "condition", "body": shown_scope},
                {"name": "function", "body": {"kind": "formula", "expr": {"tex": "f : X → X"}}}]}}]}
        row, checked = _compare_scope_translation(legacy, plan, "fixture")
        self.assertEqual((row["status"], checked), ("pass", 2))
        for declaration, field in ((0, False), (1, True)):
            changed = deepcopy(plan)
            target = changed["blocks"][declaration]["value"]
            target = target["fields"][0] if field else target
            target["body" if field else "displayBody"] = {"kind": "formula", "expr": {"tex": "P(x)"}}
            self.assertEqual(_compare_scope_translation(legacy, changed, "fixture")[0]["status"], "fail")
        renamed = deepcopy(plan)
        renamed["blocks"][1]["value"]["fields"][0]["name"] = "other"
        self.assertEqual(_compare_scope_translation(legacy, renamed, "fixture")[0]["status"], "fail")

    def test_nested_scope_gate_rejects_lost_assumptions_math_and_binder_order(self) -> None:
        def formula(tex: str, reference: str) -> dict:
            return {"kind": "formula", "expr": {"tex": tex, "references": [reference]}}

        old = {"kind": "scope", "label": "For every",
               "bindings": [{"id": "x", "bindingTex": "x\\in X"}],
               "body": {"kind": "scope", "label": "If",
                        "bindings": [{"id": "h1", "type": {"tex": "P(x)", "references": ["x"]}},
                                     {"id": "h2", "type": {"tex": "Q(x)", "references": ["x"]}}],
                        "premises": [formula("P(x)", "x"), formula("Q(x)", "x")],
                        "body": {"kind": "scope", "label": "For every",
                                 "bindings": [{"id": "y", "bindingTex": "y\\in Y"}],
                                 "body": {"kind": "group", "children": []}}}}
        new = {"kind": "scope", "label": "For every",
               "bindings": [{"id": "x", "tex": "x\\in X"}],
               "body": {"kind": "assumption", "label": "If",
                        "bindings": [{"id": "h1", "tex": "P(x)",
                                      "formula": {"tex": "P(x)", "references": ["x"]}},
                                     {"id": "h2", "tex": "Q(x)",
                                      "formula": {"tex": "Q(x)", "references": ["x"]}}],
                        "premises": [formula("P(x)", "x"), formula("Q(x)", "x")],
                        "body": {"kind": "scope", "label": "For every",
                                 "bindings": [{"id": "y", "tex": "y\\in Y"}],
                                 "body": {"kind": "group", "children": []}}}}
        self.assertEqual(_scope_semantic_errors(old, new), [])
        missing = deepcopy(new)
        missing["body"] = missing["body"]["body"]
        self.assertTrue(_scope_semantic_errors(old, missing))
        missing_tex = deepcopy(new)
        del missing_tex["bindings"][0]["tex"]
        self.assertTrue(_scope_semantic_errors(old, missing_tex))
        sourced_old, sourced_new = deepcopy(old), deepcopy(new)
        sourced_old["bindings"][0]["sources"] = [{"id": "x"}, {"id": "z"}]
        sourced_new["bindings"][0]["originalBinding"] = {
            "sources": [{"id": "x"}, {"id": "z"}]}
        self.assertEqual(_scope_semantic_errors(sourced_old, sourced_new), [])
        sourced_new["bindings"][0]["originalBinding"]["sources"].reverse()
        self.assertTrue(_scope_semantic_errors(sourced_old, sourced_new))
        changed_math = deepcopy(new)
        changed_math["body"]["premises"][1]["expr"]["tex"] = "not Q(x)"
        self.assertTrue(_scope_semantic_errors(old, changed_math))
        changed_reference = deepcopy(new)
        changed_reference["body"]["premises"][1]["expr"]["references"] = ["y"]
        self.assertTrue(_scope_semantic_errors(old, changed_reference))
        changed_binding_reference = deepcopy(new)
        changed_binding_reference["body"]["bindings"][0]["formula"] = {
            "tex": "P(x)", "references": ["y"]}
        self.assertTrue(_scope_semantic_errors(old, changed_binding_reference))
        added_premise = deepcopy(new)
        added_premise["premises"] = [formula("R(x)", "x")]
        self.assertTrue(_scope_semantic_errors(old, added_premise))
        carried = deepcopy(new)
        carried_if = carried["body"]
        carried_if["kind"] = "scope"
        carried_if["premises"] = []
        for binding, premise in zip(carried_if["bindings"], old["body"]["premises"]):
            binding["formula"] = deepcopy(premise["expr"])
        self.assertEqual(_scope_semantic_errors(old, carried), [])
        carried_if["bindings"][0]["formula"]["tex"] = "not P(x)"
        self.assertTrue(_scope_semantic_errors(old, carried))
        carried_if["bindings"][0]["formula"]["tex"] = "P(x)"
        carried_if["bindings"][0]["formula"]["references"] = ["y"]
        self.assertTrue(_scope_semantic_errors(old, carried))
        grouped_old = deepcopy(old)
        grouped_if = grouped_old["body"]
        grouped_if["bindings"] = [{"id": "h", "type": {
            "tex": r"P(x) \lor Q(x)", "references": ["x"]}}]
        grouped_if["premises"] = [{"kind": "group", "role": "alternatives",
                                   "children": [formula("P(x)", "x"),
                                                formula("Q(x)", "x")]}]
        grouped_new = deepcopy(new)
        inline_if = grouped_new["body"]
        inline_if["kind"] = "scope"
        inline_if["bindings"] = [{"id": "h", "tex": r"P(x) \lor Q(x)",
                                  "formula": {"tex": r"P(x) \lor Q(x)",
                                              "references": ["x"]}}]
        inline_if["premises"] = []
        self.assertEqual(_scope_semantic_errors(grouped_old, grouped_new), [])
        inline_if["bindings"][0]["formula"]["tex"] = "P(x)"
        self.assertTrue(_scope_semantic_errors(grouped_old, grouped_new))
        inline_if["bindings"][0]["formula"]["tex"] = r"P(x) \land Q(x)"
        self.assertTrue(_scope_semantic_errors(grouped_old, grouped_new))
        # The same collapse must work recursively inside an explicit
        # assumption, while retaining every sibling premise and binder.
        nested_old, nested_new = deepcopy(old), deepcopy(new)
        nested_old_if = deepcopy(grouped_if)
        nested_new_if = deepcopy(inline_if)
        nested_new_if["bindings"][0]["formula"]["tex"] = r"P(x) \lor Q(x)"
        nested_old_if["bindings"].append({"id": "k", "type": {
            "tex": "R(x)", "references": ["x"]}})
        nested_old_if["premises"].append(formula("R(x)", "x"))
        nested_new_if["bindings"].append({"id": "k", "tex": "R(x)",
                                           "formula": {"tex": "R(x)",
                                                       "references": ["x"]}})
        nested_old_if["body"]["body"]["children"] = [formula("S(y)", "y")]
        nested_new_if["body"]["body"]["children"] = [formula("S(y)", "y")]
        nested_old["body"]["premises"][0] = nested_old_if
        nested_new["body"]["premises"][0] = nested_new_if
        self.assertEqual(_scope_semantic_errors(nested_old, nested_new), [])
        dropped_operand = deepcopy(nested_new)
        dropped_operand["body"]["premises"][0]["bindings"][0]["formula"]["tex"] = "P(x)"
        self.assertTrue(_scope_semantic_errors(nested_old, dropped_operand))
        dropped_ref = deepcopy(nested_new)
        dropped_ref["body"]["premises"][0]["bindings"][0]["formula"]["references"] = []
        self.assertTrue(_scope_semantic_errors(nested_old, dropped_ref))
        dropped_binder = deepcopy(nested_new)
        dropped_binder["body"]["premises"][0]["bindings"].pop()
        self.assertTrue(_scope_semantic_errors(nested_old, dropped_binder))
        reordered_binders = deepcopy(nested_new)
        reordered_binders["body"]["premises"][0]["bindings"].reverse()
        self.assertTrue(_scope_semantic_errors(nested_old, reordered_binders))
        changed_child = deepcopy(nested_new)
        changed_child["body"]["premises"][0]["body"]["body"]["children"][0]["expr"]["tex"] = "T(y)"
        self.assertTrue(_scope_semantic_errors(nested_old, changed_child))
        plain_old, plain_new = deepcopy(nested_old), deepcopy(nested_new)
        plain_old["body"]["premises"][0]["premises"] = []
        plain_new["body"]["premises"][0]["premises"] = []
        self.assertEqual(_scope_semantic_errors(plain_old, plain_new), [])
        plain_new["body"]["premises"][0]["bindings"][0]["formula"]["references"] = ["y"]
        self.assertTrue(_scope_semantic_errors(plain_old, plain_new))
        reordered = deepcopy(new)
        reordered["body"]["body"]["bindings"][0] = {"id": "x", "tex": "x\\in X"}
        self.assertTrue(_scope_semantic_errors(old, reordered))

    def test_navier_sequence_premise_heading_normalization_preserves_children(self) -> None:
        old = {"kind": "group", "role": "sequence", "label": "The following hold",
               "children": [{"kind": "formula", "expr": {"tex": "P(x)",
                                                        "references": ["x"]}},
                            {"kind": "formula", "expr": {"tex": "Q(x)",
                                                        "references": ["x"]}}]}
        new = deepcopy(old)
        new["label"] = ""
        self.assertTrue(_premise_equivalent(old, new))
        changed = deepcopy(new)
        changed["children"][1]["expr"]["tex"] = "R(x)"
        self.assertFalse(_premise_equivalent(old, changed))
        changed = deepcopy(new)
        changed["children"][1]["expr"]["references"] = []
        self.assertFalse(_premise_equivalent(old, changed))
        changed = deepcopy(new)
        changed["children"].pop()
        self.assertFalse(_premise_equivalent(old, changed))
        changed = deepcopy(new)
        changed["role"] = "alternatives"
        self.assertFalse(_premise_equivalent(old, changed))
        changed = deepcopy(new)
        changed["label"] = "A different assertion"
        self.assertFalse(_premise_equivalent(old, changed))



if __name__ == "__main__":
    unittest.main()
