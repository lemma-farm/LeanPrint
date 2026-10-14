"""Compile and exercise native Manual and Blog adapters using existing dependencies.

All generated oleans remain under this experiment; upstream dependency trees are
read-only. The Slides build has a separate temporary source-only driver.
"""

import os
import pathlib
import subprocess


ROOT = pathlib.Path("/home/jaume/Projects/LeanPrint")
BACKEND = pathlib.Path("/home/jaume/Projects/Research/ChatGPT/LiveVerso/backend")
VERSO = BACKEND / ".lake/packages/verso"
PKG = ROOT / "packages/verso"
OUT = ROOT / "experiments/verso/output/lib/lean"
REFERENCE = pathlib.Path("/home/jaume/Projects/AnalysisDefs/tools/leanprint")


def main():
    deps = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=BACKEND, text=True
    ).strip()
    env = dict(os.environ, LEAN_PATH=f"{OUT}:{deps}")

    def compile_module(name, source_root, source_path=None):
        source = source_path or source_root / (name.replace(".", "/") + ".lean")
        target = OUT / (name.replace(".", "/") + ".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        print("Compiling", name, flush=True)
        subprocess.run(
            ["lean", "-R", str(source_root), "-o", str(target), str(source)],
            cwd=source_root, env=env, check=True,
        )

    for name in ["LeanPrint.Core.Model", "LeanPrint.Core.Validate", "LeanPrint.Core.Plan"]:
        compile_module(name, ROOT)
    compile_module("HostCases", ROOT / "experiments/verso")
    blog = VERSO / "src/verso-blog"
    for name in [
        "VersoBlog.LexedText", "VersoBlog.Basic",
        "VersoBlog.LiterateLeanPage.Options", "VersoBlog.LiterateModuleDocs",
        "VersoBlog.Component.Ext",
        "VersoBlog.Component", "VersoBlog.Traverse", "VersoBlog.Site",
        "VersoBlog.Template",
    ]:
        compile_module(name, blog)
    for name in [
        "LeanPrintVerso.Generic", "LeanPrintVerso.Html",
        "LeanPrintVerso.Manual", "LeanPrintVerso.Blog",
        "LeanPrintVerso.Interactive",
    ]:
        compile_module(name, PKG)
    compile_module("LeanPrintVerso", PKG)
    compile_module("LeanPrint.Reference", REFERENCE, REFERENCE / "Reference.lean")
    for name in ["NativeManual", "NativeBlog", "NativeLiterate"]:
        print("Running", name, flush=True)
        subprocess.run(
            ["lean", "-R", str(PKG), "--run", str(PKG / f"tests/{name}.lean")],
            cwd=PKG, env=env, check=True,
        )
    print("Running NativeBlueprintReference", flush=True)
    subprocess.run(
        ["lean", "-R", str(PKG), str(PKG / "tests/NativeBlueprintReference.lean")],
        cwd=PKG, env=env, check=True,
    )
    if (ROOT / "web/dist/leanprint-runtime.js").is_file():
        print("Running NativeInteractive", flush=True)
        subprocess.run(
            ["lean", "-R", str(PKG), "--run", str(PKG / "tests/NativeInteractive.lean")],
            cwd=PKG, env=env, check=True,
        )
    else:
        print("Skipping opt-in NativeInteractive: build browser runtime first", flush=True)


if __name__ == "__main__":
    main()
