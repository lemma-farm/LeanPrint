#!/usr/bin/env python3
"""Summarize ExtractionProfile.lean stages and Lean's native profiler table.

Run one declaration per process for attributable native profiler totals, e.g.:

  LEANPRINT_PROFILE_CASE=0 LEANPRINT_PROFILE_REPEATS=1 \
    LEANPRINT_PROFILE_VALIDATE=0 \
    python3 scripts/build.py experiments/performance/ExtractionProfile.lean \
      -Dprofiler=true -Dprofiler.threshold=1000 2> lean-profiler.txt
  python3 experiments/performance/report_extraction_profile.py \
    output/extraction-profile/extraction-profile.json \
    --profiler-stderr lean-profiler.txt

The native cumulative table reports exclusive time per category, but no call
counts or per-declaration attribution. Use LEANPRINT_PROFILE_CASE to isolate a
declaration. Timings from profiler-enabled runs include profiler overhead.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import statistics
import warnings


PHASES = (
    ("snapshotRestorationMs", "Snapshot restoration"),
    ("scopeAssemblyMs", "Scope assembly"),
    ("declarationPrintingMs", "Declaration printing"),
    ("metadataMs", "Metadata"),
    ("legacyAssemblyMs", "Legacy assembly"),
    ("legacyConversionMs", "Legacy conversion"),
    ("selectionConversionMs", "Selection conversion"),
    ("unattributedBoundaryMs", "Timing boundaries and loop overhead"),
    ("extractionTotalMs", "Extraction total"),
    ("planningAndValidationMs", "Planning and validation"),
)


def cumulative_times(text: str) -> dict[str, float]:
    """Read the final cumulative table; profiler.threshold does not hide it."""
    marker = "cumulative profiling times:\n"
    if marker not in text:
        return {}
    tail = text.rsplit(marker, 1)[1]
    times = {}
    factors = {"ns": 1e-6, "µs": 1e-3, "μs": 1e-3, "us": 1e-3, "ms": 1.0, "s": 1000.0}
    for line in tail.splitlines():
        match = re.fullmatch(
            r"\s+(.+?)\s+([0-9]+(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?)(ns|µs|μs|us|ms|s)\s*",
            line,
        )
        if match:
            times[match.group(1)] = float(match.group(2)) * factors[match.group(3)]
        elif line.startswith("\t"):
            warnings.warn(f"Unparsed cumulative profiler line: {line!r}", stacklevel=2)
        elif times:
            break
    return times


def print_case(case: dict) -> None:
    samples = case["samples"]
    print(f"\n{case['name']} ({case['packetBytes']} packet bytes; {len(samples)} samples)")
    print("| Phase | Median ms | Range ms |")
    print("| --- | ---: | ---: |")
    for key, label in PHASES:
        values = [float(sample[key]) for sample in samples]
        if values:
            print(
                f"| {label} | {statistics.median(values):.3f} | "
                f"{min(values):.3f}–{max(values):.3f} |"
            )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile_json", type=Path)
    parser.add_argument("--profiler-stderr", type=Path)
    parser.add_argument("--top", type=int, default=30)
    args = parser.parse_args()

    report = json.loads(args.profile_json.read_text())
    print(
        f"Lean {report['toolchain']}; vocabulary entries: {report['vocabularyEntries']}; "
        f"public equivalence checked: {report['validatedAgainstPublic']}"
    )
    for case in report["cases"]:
        print_case(case)

    if args.profiler_stderr:
        times = cumulative_times(args.profiler_stderr.read_text())
        relevant = {
            category: ms
            for category, ms in times.items()
            if category.startswith(("LeanTeX.", "LeanPrint."))
        }
        print("\nNative profiler (exclusive category times; no call counts)")
        if not relevant:
            print("No LeanTeX/LeanPrint cumulative categories found.")
            return
        print("| Category | ms |")
        print("| --- | ---: |")
        for category, ms in sorted(relevant.items(), key=lambda item: -item[1])[: args.top]:
            print(f"| {category} | {ms:.3f} |")
        print(f"Total LeanTeX/LeanPrint exclusive time: {sum(relevant.values()):.3f} ms")


if __name__ == "__main__":
    main()
