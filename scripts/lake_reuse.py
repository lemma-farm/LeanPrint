"""Run optional Verso Lake build/exe against one already-built dependency tree.

This validation helper creates a temporary *path manifest* in the optional
package. It checks for stale upstream targets before building and removes the
manifest on exit. A normal installation should use Lake's pinned Git manifest.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
PACKAGE = ROOT / "packages" / "verso"
MANIFEST = PACKAGE / "lake-manifest.json"
NAMES = ("verso", "Cli", "illuminate", "plausible", "MD4Lean", "subverso")
LOCAL_TARGETS = ("LeanPrint", "LeanTeX", "Main", "LegacyMain", "«leanprint-tex»", "leanprint")


def preflight(lake_args: list[str], *, verbose: bool = False) -> int:
    """Reject an operation that would compile into the shared dependency tree."""
    if lake_args[0] == "build":
        probe = ["build", *lake_args[1:]]
    elif lake_args[0] == "exe" and len(lake_args) >= 2:
        probe = ["build", lake_args[1]]
    else:
        print("this reuse helper accepts only Lake build and exe commands", file=sys.stderr)
        return 2
    result = subprocess.run(["lake", "--no-build", *probe], cwd=PACKAGE,
                            text=True, capture_output=True, check=False)
    if verbose:
        print(result.stdout + result.stderr, end="")
        print(f"Lake no-build exit status: {result.returncode}")
    failures = re.findall(r"^✖ \[\d+/\d+\] Building ([^\n]+)$",
                          result.stdout + result.stderr, re.MULTILINE)
    shared = [name for name in failures if not name.startswith(LOCAL_TARGETS)]
    if shared:
        print("refusing to rebuild shared dependency targets: " + ", ".join(shared),
              file=sys.stderr)
        return 2
    if result.returncode and not failures:
        print(result.stdout + result.stderr, file=sys.stderr)
        return result.returncode
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", type=Path, required=True,
                        help="existing built LiveVerso backend checkout")
    parser.add_argument("--preflight-only", action="store_true",
                        help="check shared dependency freshness without building")
    parser.add_argument("lake_args", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    if not args.lake_args:
        parser.error("provide a Lake command, such as build leanprint-tex")
    if MANIFEST.exists():
        parser.error(f"refusing to replace an existing manifest: {MANIFEST}")

    packages = args.backend.resolve() / ".lake" / "packages"
    entries = []
    for name in NAMES:
        source = packages / name
        config = "lakefile.toml" if (source / "lakefile.toml").is_file() else "lakefile.lean"
        if not (source / config).is_file():
            parser.error(f"missing dependency source: {source}")
        entries.append({"type": "path", "scope": "", "name": name,
                        "inherited": name != "verso", "dir": str(source),
                        "configFile": config, "manifestFile": "lake-manifest.json"})
    entries.append({"type": "path", "scope": "", "name": "leanprint",
                    "inherited": False, "dir": "../..", "configFile": "lakefile.toml",
                    "manifestFile": "lake-manifest.json"})
    manifest = {"version": "1.2.0", "lakeDir": ".lake",
                "packagesDir": ".lake/packages", "fixedToolchain": False,
                "packages": entries}
    MANIFEST.write_text(json.dumps(manifest, indent=2) + "\n")
    try:
        check = preflight(args.lake_args, verbose=args.preflight_only)
        if check or args.preflight_only:
            return check
        return subprocess.run(["lake", *args.lake_args], cwd=PACKAGE, check=False).returncode
    finally:
        MANIFEST.unlink()


if __name__ == "__main__":
    raise SystemExit(main())
