"""Architecture gates that do not need Mathlib, Verso, or generated artifacts."""
from __future__ import annotations

from collections import defaultdict
from pathlib import Path
import re
import unittest


ROOT = Path(__file__).resolve().parents[1]
IMPORT = re.compile(r"^\s*(?:(?:public|meta)\s+)*import\s+(.+?)\s*$", re.M)


def module_imports(path: Path) -> list[str]:
    # Lean permits several imports on one line. Ignore comments in this deliberately
    # simple check; a comment cannot create a real forbidden dependency.
    return [name for group in IMPORT.findall(path.read_text(encoding="utf-8"))
            for name in group.split()]


class ArchitectureTests(unittest.TestCase):
    def test_core_has_only_core_or_lean_dependencies(self) -> None:
        core = sorted((ROOT / "LeanPrint/Core").rglob("*.lean"))
        self.assertGreaterEqual(len(core), 2)
        for path in core:
            with self.subTest(path=path.relative_to(ROOT)):
                bad = [name for name in module_imports(path)
                       if not (name == "Lean" or name.startswith(("Lean.", "Init.", "Std.",
                                                                  "LeanPrint.Core.")))]
                self.assertEqual(bad, [], "Core must compile without Mathlib, Verso, or the legacy bridge")

    def test_package_dependency_direction(self) -> None:
        for package, forbidden in {
            "mathlib": ("AnalysisDefs", "Verso", "LeanPrintVerso"),
            "analysisdefs": ("Verso", "LeanPrintVerso"),
            "verso": ("AnalysisDefs",),
        }.items():
            for path in (ROOT / "packages" / package).rglob("*.lean"):
                with self.subTest(path=path.relative_to(ROOT)):
                    bad = [name for name in module_imports(path)
                           if name.startswith(forbidden)]
                    self.assertEqual(bad, [], f"{package} adapter crosses its dependency boundary")

    def test_no_upstream_module_shadowing(self) -> None:
        roots = [ROOT / "LeanPrint", ROOT / "packages/mathlib", ROOT / "packages/analysisdefs",
                 ROOT / "packages/verso"]
        shadowed = [str(p.relative_to(ROOT)) for base in roots for p in base.rglob("*.lean")
                    if p.relative_to(base).parts[0] in {"Verso", "Mathlib", "AnalysisDefs"}]
        self.assertEqual(shadowed, [], "Adapters must not install replacement upstream modules")

    def test_module_name_has_single_owner(self) -> None:
        owners: dict[str, list[str]] = defaultdict(list)
        for base in (ROOT, ROOT / "vendor", ROOT / "packages/mathlib",
                     ROOT / "packages/analysisdefs", ROOT / "packages/verso"):
            # The repository root is restricted to its top-level LeanPrint tree.
            files = (base / "LeanPrint").rglob("*.lean") if base == ROOT else base.rglob("*.lean")
            for path in files:
                module = ".".join(path.relative_to(base).with_suffix("").parts)
                owners[module].append(str(path.relative_to(ROOT)))
        duplicates = {name: paths for name, paths in owners.items() if len(paths) > 1}
        self.assertEqual(duplicates, {}, "Duplicate Lean module names depend on LEAN_PATH ordering")

    def test_emitters_do_not_reconstruct_legacy_logical_tree(self) -> None:
        # These keys belong to legacy expression inspection. Output consumers may
        # read planned node kinds, paths, labels, and formula TeX, but not infer
        # connectives or quantifiers from application heads or Lean syntax.
        candidates = list((ROOT / "python").rglob("*.py")) + list((ROOT / "web").rglob("*.ts"))
        forbidden = re.compile(r"(?:\[|get\(|getObjVal\??|\.)(?:\s*['\"])(fn|args|binderGroup|layout)(?:['\"])")
        for path in candidates:
            with self.subTest(path=path.relative_to(ROOT)):
                self.assertIsNone(forbidden.search(path.read_text(encoding="utf-8")),
                                  "Renderer is inspecting legacy expression semantics")


if __name__ == "__main__":
    unittest.main()
