"""Compile pinned VersoSlides modules against an existing Verso dependency tree.

The checkout and all generated oleans live in a TemporaryDirectory and are
removed on exit. Only the pinned archive's sources and required vendored assets
are extracted; no .lake/.git or build outputs are copied.
"""

import io
import os
import pathlib
import re
import subprocess
import tarfile
import tempfile
import urllib.request

REV = "5326d4f24c94604d8cd82257593aa51ccb0291f1"
URL = f"https://codeload.github.com/leanprover/verso-slides/tar.gz/{REV}"
BACKEND = pathlib.Path("/home/jaume/Projects/Research/ChatGPT/LiveVerso/backend")
PROJECT = pathlib.Path("/home/jaume/Projects/LeanPrint")
IMPORT = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+([A-Za-z0-9_.]+)", re.M)


def main():
    backend_path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=BACKEND, text=True
    ).strip()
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
        env = dict(os.environ, LEAN_PATH=f"{output}:{backend_path}")
        seen = set()
        stack = set()

        def compile_module(name):
            if name in seen:
                return
            if name in stack:
                raise RuntimeError(f"cyclic imports: {name}")
            src = source / (name.replace(".", "/") + ".lean")
            if not src.exists():
                return  # supplied by the already-built Verso dependencies
            stack.add(name)
            for dep in IMPORT.findall(src.read_text()):
                compile_module(dep)
            stack.remove(name)
            dest = output / (name.replace(".", "/") + ".olean")
            dest.parent.mkdir(parents=True, exist_ok=True)
            print("Compiling", name, flush=True)
            subprocess.run(
                ["lean", "-R", str(source), "-o", str(dest), str(src)],
                cwd=source, env=env, check=True,
            )
            seen.add(name)

        compile_module("VersoSlides")
        print(f"Compiled {len(seen)} pinned VersoSlides modules", flush=True)
        adapter_root = PROJECT / "packages/verso"
        slides_root = PROJECT / "packages/slides"
        for mod, root in [
            ("LeanPrint.Core.Model", PROJECT),
            ("LeanPrint.Core.Validate", PROJECT),
            ("LeanPrint.Core.Plan", PROJECT),
            ("HostCases", PROJECT / "experiments/verso"),
            ("LeanPrintVerso.Generic", adapter_root),
            ("LeanPrintVerso.Html", adapter_root),
        ]:
            path = root / (mod.replace(".", "/") + ".lean")
            dest = output / (mod.replace(".", "/") + ".olean")
            dest.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run(
                ["lean", "-R", str(root), "-o", str(dest), str(path)],
                cwd=root, env=env, check=True,
            )
        adapter_olean = output / "LeanPrintVerso/Slides.olean"
        adapter_olean.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(
            ["lean", "-R", str(slides_root), "-o", str(adapter_olean),
             str(slides_root / "LeanPrintVerso/Slides.lean")],
            cwd=slides_root, env=env, check=True,
        )
        subprocess.run(
            ["lean", "-R", str(slides_root), "-o",
             str(output / "LeanPrintVersoSlides.olean"),
             str(slides_root / "LeanPrintVersoSlides.lean")],
            cwd=slides_root, env=env, check=True,
        )
        subprocess.run(
            ["lean", "-R", str(slides_root), "--run",
             str(slides_root / "tests/NativeSlides.lean")],
            cwd=slides_root, env=env, check=True,
        )


if __name__ == "__main__":
    main()
