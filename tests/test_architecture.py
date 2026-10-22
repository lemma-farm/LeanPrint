"""Architecture gates that do not need Mathlib, Verso, or generated artifacts."""
from __future__ import annotations

from collections import defaultdict
from pathlib import Path
import re
import os
import tomllib
import unittest


ROOT = Path(__file__).resolve().parents[1]
IMPORT = re.compile(r"^\s*(?:(?:public|meta)\s+)*import\s+(.+?)\s*$", re.M)



def source_files(base: Path, suffix: str):
    """Inspect owned source, including new files, without traversing build trees."""
    excluded = {".git", ".lake", ".local", "node_modules", "dist", "output", "__pycache__"}
    for directory, children, files in os.walk(base):
        children[:] = sorted(name for name in children if name not in excluded)
        for name in sorted(files):
            if name.endswith(suffix):
                yield Path(directory) / name


def module_imports(path: Path) -> list[str]:
    # Lean permits several imports on one line. Ignore comments in this deliberately
    # simple check; a comment cannot create a real forbidden dependency.
    return [name for group in IMPORT.findall(path.read_text(encoding="utf-8"))
            for name in group.split()]


class ArchitectureTests(unittest.TestCase):
    def test_core_has_only_core_or_lean_dependencies(self) -> None:
        core = list(source_files(ROOT / "LeanPrint/Core", ".lean"))
        self.assertGreaterEqual(len(core), 2)
        for path in core:
            with self.subTest(path=path.relative_to(ROOT)):
                bad = [name for name in module_imports(path)
                       if not (name == "Lean" or name.startswith(("Lean.", "Init.", "Std.",
                                                                  "LeanPrint.Core.")))]
                self.assertEqual(bad, [], "Core must compile without Mathlib, Verso, or the legacy bridge")

    def test_package_dependency_direction(self) -> None:
        for package, forbidden in {
            "packages/mathlib": ("AnalysisDefs", "Verso", "LeanPrintVerso"),
            "tests/support/analysisdefs": ("Verso", "LeanPrintVerso"),
            "packages/verso": ("AnalysisDefs",),
        }.items():
            for path in source_files(ROOT / package, ".lean"):
                with self.subTest(path=path.relative_to(ROOT)):
                    bad = [name for name in module_imports(path)
                           if name.startswith(forbidden)]
                    self.assertEqual(bad, [], f"{package} adapter crosses its dependency boundary")

    def test_no_upstream_module_shadowing(self) -> None:
        roots = [ROOT / "LeanPrint", ROOT / "packages/mathlib", ROOT / "tests/support/analysisdefs",
                 ROOT / "packages/verso"]
        shadowed = [str(p.relative_to(ROOT)) for base in roots for p in source_files(base, ".lean")
                    if p.relative_to(base).parts[0] in {"Verso", "Mathlib", "AnalysisDefs"}]
        self.assertEqual(shadowed, [], "Adapters must not install replacement upstream modules")

    def test_module_name_has_single_owner(self) -> None:
        owners: dict[str, list[str]] = defaultdict(list)
        for base in (ROOT, ROOT / "vendor", ROOT / "packages/mathlib",
                     ROOT / "tests/support/analysisdefs", ROOT / "packages/verso",
                     ROOT / "packages/slides", ROOT / "packages/proofwidgets"):
            # The repository root is restricted to its top-level LeanPrint tree.
            files = source_files(base / "LeanPrint", ".lean") if base == ROOT else source_files(base, ".lean")
            for path in files:
                module = ".".join(path.relative_to(base).with_suffix("").parts)
                owners[module].append(str(path.relative_to(ROOT)))
        duplicates = {name: paths for name, paths in owners.items() if len(paths) > 1}
        self.assertEqual(duplicates, {}, "Duplicate Lean module names depend on LEAN_PATH ordering")

    def test_lake_libraries_own_their_modules_without_namespace_overlap(self) -> None:
        # Lake roots own descendants; an exact glob owns only its named module.
        # This matters when an optional profile extends the LeanPrint namespace.
        def prefix(root: str, module: str) -> bool:
            return module == root or module.startswith(root + ".")

        def matches(glob: str, module: str) -> bool:
            if glob.endswith(".+"):
                return module.startswith(glob[:-2] + ".")
            if glob.endswith(".*"):
                return prefix(glob[:-2], module)
            return glob == module

        libraries = []
        modules = {}
        for relative in (".", "packages/mathlib", "packages/verso", "packages/slides",
                         "packages/proofwidgets", "tests/support/analysisdefs"):
            package = ROOT / relative
            config = tomllib.loads((package / "lakefile.toml").read_text())
            for library in config["lean_lib"]:
                roots = library.get("roots", [library["name"]])
                globs = library.get("globs", roots)
                libraries.append((relative, library["name"], roots, globs))
                source = package / library.get("srcDir", ".")
                candidates = list(source_files(source, ".lean"))
                if relative == "." and source == package:
                    candidates = list(source_files(source / "LeanPrint", ".lean"))
                    candidates.append(source / "LeanPrint.lean")
                for path in candidates:
                    module = ".".join(path.relative_to(source).with_suffix("").parts)
                    if module.split(".")[0] in {"LeanPrint", "LeanTeX", "LeanPrintVerso",
                                               "LeanPrintVersoSlides", "LeanPrintProofWidgets", "Math"}:
                        modules[module] = (relative, path)

        for module, (package, path) in modules.items():
            with self.subTest(module=module, path=path.relative_to(ROOT)):
                owners = [(owner, name) for owner, name, roots, globs in libraries
                          if any(prefix(root, module) for root in roots) or
                          any(matches(glob, module) for glob in globs)]
                self.assertEqual(len(owners), 1, f"Ambiguous or missing Lake ownership: {owners}")
                self.assertEqual(owners[0][0], package, "Module belongs to a different physical package")
                owner, name, roots, globs = next(lib for lib in libraries
                                               if (lib[0], lib[1]) == owners[0])
                buildable = any(matches(glob, module) for glob in globs) or any(
                    prefix(root, module) and any(matches(glob, root) for glob in globs)
                    for root in roots)
                self.assertTrue(buildable, "Lake owns the module but cannot build it")

    def test_emitters_do_not_reconstruct_legacy_logical_tree(self) -> None:
        # These keys belong to legacy expression inspection. Output consumers may
        # read planned node kinds, paths, labels, and formula TeX, but not infer
        # connectives or quantifiers from application heads or Lean syntax.
        candidates = list(source_files(ROOT / "tests/reference", ".py")) + list(source_files(ROOT / "web", ".ts"))
        forbidden = re.compile(r"(?:\[|get\(|getObjVal\??|\.)(?:\s*['\"])(fn|args|binderGroup|layout)(?:['\"])")
        for path in candidates:
            with self.subTest(path=path.relative_to(ROOT)):
                self.assertIsNone(forbidden.search(path.read_text(encoding="utf-8")),
                                  "Renderer is inspecting legacy expression semantics")


if __name__ == "__main__":
    unittest.main()
