"""Build and exercise the installed wheel from outside the source checkout.

The scratch source contains only packaging, Python, and web files. It never
copies a Lean dependency tree, .lake, .git, or existing build output.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
import zipfile


ROOT = Path(__file__).resolve().parents[1]


def run(command: list[str], *, cwd: Path, env: dict[str, str], expect: int = 0) -> subprocess.CompletedProcess[str]:
    result = subprocess.run(command, cwd=cwd, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=120)
    if result.returncode != expect:
        raise AssertionError(f"{' '.join(command)} returned {result.returncode}; expected {expect}\n"
                             f"{result.stdout[-3000:]}")
    return result


def specimen() -> dict:
    theorem = {
        "id": "Install.smoke", "name": "Install.smoke", "title": "Installed renderer smoke",
        "kind": "theorem", "doc": "A real scope survives packaging.", "leanType": "∀ x : X, x = x",
        "hasSorry": False, "signature": None, "contextRows": [], "fields": [], "parents": [],
        "fieldsLabel": "", "definitionLabel": "", "source": None, "writtenAs": None,
        "newPage": False, "htmlMacros": {},
        "displayBody": {"kind": "scope", "label": "For every", "assumptions": False,
                        "bindings": [{"id": "x#1", "formula": {"tex": "x : X"}}],
                        "continuation": "", "compactBody": False, "joinNextScope": False,
                        "body": {"kind": "formula", "expr": {"tex": "x = x"}}},
    }
    shorthand = {
        "schema": 3, "contractVersion": 2, "title": "Installed LeanPrint", "assets": {
            "texPreamble": "", "htmlMacros": {}, "glyphs": {"Ω": r"\ensuremath{\Omega}"}},
        "blocks": [{"kind": "declaration", "value": theorem},
                   {"kind": "formula", "expr": {"tex": "",
                                                "leanFallback": "<img src=x onerror=alert(1)> & Ω"}}],
    }

    completed = subprocess.run(
        ['node', '--input-type=module', '-e',
         "import {completeFixturePlan} from './web/test_fixtures.ts'; "
         "let text=''; for await (const part of process.stdin) text += part; "
         "console.log(JSON.stringify(completeFixturePlan(JSON.parse(text))));"],
        cwd=ROOT, input=json.dumps(shorthand), text=True, capture_output=True, check=True)
    return json.loads(completed.stdout)


class InstallTests(unittest.TestCase):
    def test_installed_wheel_and_runtime_contract(self) -> None:
        node = shutil.which("node")
        latex = shutil.which("pdflatex")
        self.assertIsNotNone(node, "Node 24+ is required to exercise installed HTML")
        self.assertIsNotNone(latex, "pdflatex is required to exercise installed PDF")
        liveverso = Path(os.environ.get("LEANPRINT_VERSO_PROJECT",
                                        "/home/jaume/Projects/Research/ChatGPT/LiveVerso/backend")).parent
        katex = Path(os.environ.get("KATEX_MODULE", liveverso / "node_modules/katex/dist/katex.js"))
        css = Path(os.environ.get("KATEX_CSS", liveverso / "node_modules/katex/dist/katex.min.css"))
        self.assertTrue(katex.is_file(), f"Set KATEX_MODULE to an existing KaTeX JS bundle: {katex}")
        self.assertTrue(css.is_file(), f"Set KATEX_CSS to an existing KaTeX CSS file: {css}")

        with tempfile.TemporaryDirectory(prefix="leanprint-install-") as temporary:
            scratch = Path(temporary)
            source = scratch / "source"
            source.mkdir()
            shutil.copy2(ROOT / "pyproject.toml", source / "pyproject.toml")
            shutil.copy2(ROOT / "LICENSE", source / "LICENSE")
            ignored = shutil.ignore_patterns("__pycache__", "*.egg-info", "node_modules", ".lake", ".git", "build", "dist")
            shutil.copytree(ROOT / "python", source / "python", ignore=ignored)
            shutil.copytree(ROOT / "web", source / "web", ignore=ignored)
            wheels = scratch / "wheels"
            wheels.mkdir()
            clean_env = os.environ.copy()
            clean_env.pop("PYTHONPATH", None)
            clean_env.update(PIP_NO_INDEX="1", PIP_DISABLE_PIP_VERSION_CHECK="1")
            run([sys.executable, "-m", "pip", "wheel", ".", "--no-deps", "--no-index",
                 "--no-build-isolation", "-w", str(wheels)], cwd=source, env=clean_env)
            wheel_files = list(wheels.glob("leanprint-*.whl"))
            self.assertEqual(len(wheel_files), 1, "Expected exactly one built wheel")
            wheel = wheel_files[0]
            with zipfile.ZipFile(wheel) as archive:
                names = archive.namelist()
            for name in ("render-cli.ts", "render.ts", "plan.ts", "contract.ts", "katex-notice.ts", "package.json"):
                self.assertTrue(any(p.endswith("share/leanprint/web/" + name) for p in names),
                                f"Wheel omits packaged web dependency {name}")

            venv = scratch / "venv"
            run([sys.executable, "-m", "venv", str(venv)], cwd=scratch, env=clean_env)
            python = venv / "bin/python"
            cli = venv / "bin/leanprint-reference"
            run([str(python), "-m", "pip", "install", "--no-index", "--no-deps", str(wheel)],
                cwd=scratch, env=clean_env)
            location = run([str(python), "-c", "import leanprint.__main__; print(leanprint.__main__.__file__)"],
                           cwd=scratch, env=clean_env).stdout.strip()
            self.assertTrue(Path(location).resolve().is_relative_to(venv.resolve()), location)
            self.assertFalse(Path(location).resolve().is_relative_to(ROOT.resolve()), location)
            installed_web = venv / "share/leanprint/web/render-cli.ts"
            self.assertTrue(installed_web.is_file(), "Wheel did not install the web renderer under sys.prefix")

            runtime = scratch / "outside-checkout"
            runtime.mkdir()
            plan = runtime / "plan.json"
            plan.write_text(json.dumps(specimen(), ensure_ascii=False), encoding="utf-8")
            render_env = clean_env.copy()
            render_env.update(KATEX_MODULE=str(katex), KATEX_CSS=str(css))
            traces = []
            for kind in ("tex", "html", "pdf"):
                output = runtime / f"document.{kind}"
                trace = runtime / f"{kind}.trace.json"
                run([str(cli), "render", str(plan), "--format", kind,
                     "--output", str(output), "--trace", str(trace)], cwd=runtime, env=render_env)
                self.assertGreater(output.stat().st_size, 100)
                self.assertTrue(trace.is_file(), f"Missing {kind} consumer trace")
                traces.append(json.loads(trace.read_text(encoding="utf-8")))
            self.assertEqual(traces[0], traces[1], "Installed TeX and HTML consumed different plans")
            self.assertEqual(traces[0], traces[2], "PDF path consumed a different plan")
            self.assertTrue((runtime / "document.pdf").read_bytes().startswith(b"%PDF-"))
            html = (runtime / "document.html").read_text(encoding="utf-8")
            self.assertIn("For every", html)
            self.assertIn("&lt;img src=x onerror=alert(1)&gt; &amp; Ω", html)
            self.assertNotIn("<img src=x", html)

            bad = specimen()
            bad["schema"] = 999
            plan.write_text(json.dumps(bad), encoding="utf-8")
            rejected = subprocess.run([str(cli), "render", str(plan), "--format", "tex",
                                       "--output", str(runtime / "bad.tex")], cwd=runtime,
                                      env=render_env, text=True, capture_output=True)
            self.assertNotEqual(rejected.returncode, 0)
            self.assertIn("schema", (rejected.stdout + rejected.stderr).lower())

            for version in (None, 999):
                invalid = specimen()
                if version is None:
                    invalid.pop("contractVersion")
                else:
                    invalid["contractVersion"] = version
                plan.write_text(json.dumps(invalid), encoding="utf-8")
                for kind in ("tex", "html"):
                    with self.subTest(contractVersion=version, format=kind):
                        rejected = subprocess.run(
                            [str(cli), "render", str(plan), "--format", kind,
                             "--output", str(runtime / f"bad-contract.{kind}")],
                            cwd=runtime, env=render_env, text=True, capture_output=True)
                        self.assertNotEqual(rejected.returncode, 0)
                        self.assertIn("contract version", (rejected.stdout + rejected.stderr).lower())

            plan.write_text(json.dumps(specimen(), ensure_ascii=False), encoding="utf-8")
            no_latex = render_env.copy()
            no_latex["PATH"] = str(venv / "bin")
            missing_pdf = subprocess.run([str(cli), "render", str(plan), "--format", "pdf",
                                          "--output", str(runtime / "missing.pdf")], cwd=runtime,
                                         env=no_latex, text=True, capture_output=True)
            self.assertNotEqual(missing_pdf.returncode, 0)
            self.assertIn("pdflatex", missing_pdf.stderr)

            missing_node = subprocess.run([str(cli), "render", str(plan), "--format", "html",
                                           "--output", str(runtime / "missing-node.html")], cwd=runtime,
                                          env=no_latex, text=True, capture_output=True)
            self.assertNotEqual(missing_node.returncode, 0)
            self.assertIn("Node 24+ on PATH", missing_node.stderr)

            no_katex = render_env.copy()
            no_katex["KATEX_MODULE"] = str(runtime / "missing-katex.js")
            missing_html = subprocess.run([str(cli), "render", str(plan), "--format", "html",
                                           "--output", str(runtime / "missing.html")], cwd=runtime,
                                          env=no_katex, text=True, capture_output=True)
            self.assertNotEqual(missing_html.returncode, 0)
            self.assertIn("KaTeX", missing_html.stdout + missing_html.stderr)
            self.assertIn("KATEX_MODULE", missing_html.stdout + missing_html.stderr)

            no_css = render_env.copy()
            no_css["KATEX_CSS"] = str(runtime / "missing-katex.css")
            missing_style = subprocess.run([str(cli), "render", str(plan), "--format", "html",
                                            "--output", str(runtime / "missing-style.html")], cwd=runtime,
                                           env=no_css, text=True, capture_output=True)
            self.assertNotEqual(missing_style.returncode, 0)
            self.assertIn("KATEX_CSS", missing_style.stdout + missing_style.stderr)


if __name__ == "__main__":
    unittest.main()
