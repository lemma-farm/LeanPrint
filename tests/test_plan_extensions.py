"""Keep the Python inspection oracle reading the same versioned selected plans."""
import copy
import json
from pathlib import Path
import unittest

from python.leanprint.render_tex import RenderError, declarations_of, render_tex_with_trace

ROOT = Path(__file__).resolve().parents[1]


def fixture(name):
    return json.loads((ROOT / "tests/contract" / name).read_text())


class PlanExtensions(unittest.TestCase):
    def test_new_comprehension_packet_and_old_versions(self):
        plan = fixture("valid-v6-comprehension.json")
        self.assertIs(declarations_of(plan)[0], plan["blocks"][0]["value"])
        tex, _ = render_tex_with_trace(plan)
        self.assertIn("such that", tex)
        for version in range(1, 6):
            with self.subTest(version=version):
                old = copy.deepcopy(plan)
                old["contractVersion"] = version
                if version < 3:
                    del old["blocks"][0]["value"]["introduction"]
                if version == 1:
                    old["declarations"] = [old["blocks"][0]["value"]]
                with self.assertRaisesRegex(RenderError, "version 6"):
                    declarations_of(old)

    def test_parent_alias_is_read_from_matching_planned_evidence(self):
        plan = fixture("valid-v6-parent-receiver.json")
        tex, trace = render_tex_with_trace(plan)
        self.assertIn(" as ", tex)
        aliases = [row for row in trace if row["path"].endswith("/receiver")]
        self.assertEqual([row["tex"] for row in aliases], ["data"])
        plan["blocks"][0]["value"]["parents"][0]["receiver"]["tex"] = "other"
        with self.assertRaisesRegex(RenderError, "contradicts"):
            declarations_of(plan)

    def test_alias_null_and_old_version_are_rejected(self):
        plan = fixture("valid-v6-parent-receiver.json")
        plan["contractVersion"] = 5
        with self.assertRaisesRegex(RenderError, "version 6"):
            declarations_of(plan)
        plan["contractVersion"] = 6
        plan["blocks"][0]["value"]["parents"][0]["receiver"] = None
        with self.assertRaisesRegex(RenderError, "not null"):
            declarations_of(plan)

    def test_existing_parents_remain_without_empty_aliases(self):
        plan = fixture("valid-v3-parent-reference.json")
        for version in (3, 4, 5, 6):
            plan["contractVersion"] = version
            self.assertEqual(len(declarations_of(plan)), 1)
            tex, trace = render_tex_with_trace(plan)
            self.assertNotIn(" as ", tex)
            self.assertFalse(any(row["path"].endswith("/receiver") for row in trace))

    def test_attached_declarations_stay_in_source_order(self):
        plan = fixture("valid-v5-attached.json")
        block = plan["blocks"][0]
        expected = [block["owner"], *(item["declaration"] for item in block["attachments"])]
        self.assertEqual(declarations_of(plan), expected)
        _, trace = render_tex_with_trace(plan)
        self.assertEqual([row["id"] for row in trace if row["kind"] == "declaration"],
                         [declaration["id"] for declaration in expected])


if __name__ == "__main__":
    unittest.main()
