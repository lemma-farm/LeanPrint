"""Optional task-local TeX environment for validation commands only.

Production LeanPrint has no checkout-specific TeX paths. When the local
validation runtime is absent, callers keep their normal installed tools.
"""

from __future__ import annotations

import os
from pathlib import Path
from typing import Mapping


def with_optional_tex_runtime(env: Mapping[str, str], root: Path) -> dict[str, str]:
    result = dict(env)
    runtime = root / ".local/tex-runtime/usr"
    if not runtime.is_dir():
        return result
    texmf = runtime / "share/texlive/texmf-dist"
    if texmf.is_dir():
        result.setdefault("TEXMFHOME", str(texmf))
    binaries = runtime / "bin"
    if binaries.is_dir():
        result["PATH"] = os.pathsep.join(
            [str(binaries), *([result["PATH"]] if result.get("PATH") else [])])
    libraries = [runtime / "lib/x86_64-linux-gnu",
                 root / ".local/browser-libs/usr/lib/x86_64-linux-gnu"]
    local = [str(path) for path in libraries if path.is_dir()]
    if local:
        result["LD_LIBRARY_PATH"] = os.pathsep.join(
            [*local, *([result["LD_LIBRARY_PATH"]] if result.get("LD_LIBRARY_PATH") else [])])
    return result
