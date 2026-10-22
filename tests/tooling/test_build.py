"""The validation cache must never stand in for deleted or failed source."""
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from build import Builder


class BuildSourceTests(unittest.TestCase):
    def test_stale_owned_artifact_does_not_resurrect_deleted_module(self):
        with tempfile.TemporaryDirectory(prefix="leanprint-build-source-") as temporary:
            folder = Path(temporary)
            cache = folder / "cache"
            artifact = cache / "Removed" / "Owner.olean"
            artifact.parent.mkdir(parents=True)
            artifact.write_bytes(b"stale owned cache")
            builder = Builder(source_roots=[folder / "source"], build_dir=cache)
            builder.env["LEAN_PATH"] = str(cache)
            with self.assertRaisesRegex(RuntimeError, "Missing source/dependency module: Removed.Owner"):
                builder.module("Removed.Owner")

    def test_failed_dependency_resolution_leaves_no_active_import_cycle(self):
        with tempfile.TemporaryDirectory(prefix="leanprint-build-failure-") as temporary:
            folder = Path(temporary)
            source = folder / "source"
            source.mkdir()
            (source / "Broken.lean").write_text("import Unavailable.Dependency\n")
            builder = Builder(source_roots=[source], build_dir=folder / "cache")
            builder.env["LEAN_PATH"] = str(folder / "cache")
            for _ in range(2):
                with self.assertRaisesRegex(RuntimeError, "Missing source/dependency module: Unavailable.Dependency"):
                    builder.module("Broken")
                self.assertEqual(builder.active, set())


if __name__ == "__main__":
    unittest.main()
