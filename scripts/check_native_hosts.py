#!/usr/bin/env python3
"""Run native Manual/Blog fixtures with the existing LeanPrint build harness.

The Builder writes only this repository's `.local/build` artifacts and reuses
already-built pinned Verso packages. No upstream source or dependency output is
compiled or copied by this check. Browser assets enable the optional Manual
interactive fixture; build them separately before running this script.
"""

from __future__ import annotations

from pathlib import Path
import sys

import build


ROOT = Path(__file__).resolve().parents[1]
TESTS = ROOT / "packages/verso/tests"
CASES = ("NativeManual", "NativeBlog", "NativeLiterate")


def main() -> int:
    builder = build.Builder()
    for name in CASES:
        print(f"Running {name}", flush=True)
        status = builder.run_file(TESTS / f"{name}.lean", [], run=True)
        if status:
            return status
    if (ROOT / "web/dist/leanprint-runtime.js").is_file():
        print("Running NativeInteractive", flush=True)
        return builder.run_file(TESTS / "NativeInteractive.lean", [], run=True)
    print("NativeInteractive needs the optional browser bundle; build it to run that fixture")
    return 0


if __name__ == "__main__":
    sys.exit(main())
