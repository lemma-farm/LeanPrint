"""Compile pinned VersoSlides modules against an existing Verso dependency tree.

The checkout and all generated oleans live in a TemporaryDirectory and are
removed on exit. Only the pinned archive's sources and required vendored assets
are extracted; no .lake/.git or build outputs are copied.
"""

import io
import os
import pathlib
import sys
import tarfile
import tempfile
import urllib.request

REV = "5326d4f24c94604d8cd82257593aa51ccb0291f1"
URL = f"https://codeload.github.com/leanprover/verso-slides/tar.gz/{REV}"
PROJECT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(PROJECT / "scripts"))
import build


def main():
    archive = urllib.request.urlopen(URL, timeout=60).read()
    with tempfile.TemporaryDirectory(prefix="leanprint-slides-compile-") as tmp:
        tmp = pathlib.Path(tmp)
        with tarfile.open(fileobj=io.BytesIO(archive), mode="r:gz") as tar:
            wanted = [m for m in tar.getmembers() if m.isfile() and (
                m.name.endswith(".lean") or "/vendor/" in m.name or
                "/web-lib/" in m.name or m.name.endswith("lean-toolchain")
            )]
            for member in wanted:
                target = (tmp / member.name).resolve()
                if tmp.resolve() not in target.parents:
                    raise ValueError(f"archive path escapes temporary directory: {member.name}")
                target.parent.mkdir(parents=True, exist_ok=True)
                with tar.extractfile(member) as source_file, target.open("wb") as target_file:
                    target_file.write(source_file.read())
        source = next(tmp.glob("verso-slides-*"))
        output = tmp / "olean"
        output.mkdir()
        upstream = build.Builder(source_roots=[source], build_dir=output)
        upstream.module("VersoSlides")
        print(f"Compiled {len(upstream.done)} pinned VersoSlides modules", flush=True)
        # The pinned external Slides sources use the disposable output above.
        # All LeanPrint-owned modules use the one shared Builder tree.
        builder = build.Builder()
        builder.env["LEAN_PATH"] = f"{output}{os.pathsep}{builder.env['LEAN_PATH']}"
        for module in ("HostCases", "LeanPrintVerso.Generic", "LeanPrintVerso.Html",
                       "LeanPrintVerso.Slides", "LeanPrintVersoSlides"):
            builder.module(module)
        status = builder.run_file(
            PROJECT / "packages/slides/tests/NativeSlides.lean", [], run=True)
        if status:
            raise RuntimeError(f"NativeSlides failed with exit status {status}")


if __name__ == "__main__":
    main()
