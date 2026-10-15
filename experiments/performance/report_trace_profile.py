#!/usr/bin/env python3
"""Summarize Lean 4's Firefox trace.profiler.output JSON without a web viewer.

For a focused normalization drill-down after a separate validated baseline:

  LEANPRINT_PROFILE_CASE=0 LEANPRINT_PROFILE_REPEATS=1 \
    LEANPRINT_PROFILE_VALIDATE=0 \
    python3 scripts/build.py experiments/performance/ExtractionProfile.lean \
      -Dtrace.profiler=true -Dtrace.profiler.threshold=0 \
      -Dtrace.profiler.output=extraction-trace.json
  python3 experiments/performance/report_trace_profile.py extraction-trace.json \
    --within LeanPrint.extraction

Use one selected declaration per Lean process. Start with a positive threshold
if a zero-threshold trace is too large; filtered short parent nodes then make
nesting incomplete. This format records weighted time slices, not an exact
invocation count. `Meta.whnf` covers non-easy, cache-miss WHNF paths; easy and
cached WHNF calls return before the trace node. `Meta.isDefEq` covers the Lean
trace node in isExprDefEqAuxImpl, including its child operations. Tracing adds
overhead, so compare proportions within a trace, not its wall time with an
untraced baseline.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
import json
from pathlib import Path


def summarize(
    profile: dict, within: str | None = None
) -> tuple[float, dict[str, dict[str, float]], dict[str, float]]:
    metrics: dict[str, dict[str, float]] = defaultdict(
        lambda: {"selfMs": 0.0, "coveredMs": 0.0, "inclusiveCallMs": 0.0, "slices": 0.0}
    )
    total_ms = 0.0
    relations = {"eitherMs": 0.0, "whnfAndDefEqMs": 0.0,
                 "whnfWithoutDefEqMs": 0.0}
    for thread in profile["threads"]:
        samples = thread["samples"]
        stack_table = thread["stackTable"]
        frame_table = thread["frameTable"]
        func_table = thread["funcTable"]
        strings = thread["stringArray"]
        cached_paths: dict[int, tuple[str, ...]] = {}

        def path_for(stack_index: int) -> tuple[str, ...]:
            if stack_index in cached_paths:
                return cached_paths[stack_index]
            prefix = stack_table["prefix"][stack_index]
            frame = stack_table["frame"][stack_index]
            function = frame_table["func"][frame]
            name = strings[func_table["name"][function]]
            path = (path_for(prefix) if prefix is not None else ()) + (name,)
            cached_paths[stack_index] = path
            return path

        for stack_index, weight in zip(samples["stack"], samples["weight"], strict=True):
            weight = float(weight)
            if weight <= 0:
                continue
            path = path_for(stack_index)
            if not path:
                continue
            if within and not any(
                name == within or name.startswith(within + ":") for name in path
            ):
                continue
            total_ms += weight
            metrics[path[-1]]["selfMs"] += weight
            for name in set(path):
                metrics[name]["coveredMs"] += weight
                metrics[name]["slices"] += 1
            for name in path:
                metrics[name]["inclusiveCallMs"] += weight
            has_whnf = "Meta.whnf" in path
            has_defeq = "Meta.isDefEq" in path
            if has_whnf or has_defeq:
                relations["eitherMs"] += weight
            if has_whnf and has_defeq:
                relations["whnfAndDefEqMs"] += weight
            elif has_whnf:
                relations["whnfWithoutDefEqMs"] += weight
    return total_ms, dict(metrics), relations


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("firefox_profile", type=Path)
    parser.add_argument("--top", type=int, default=30)
    parser.add_argument("--within", help="Only weight slices below this trace class or tag")
    args = parser.parse_args()
    total_ms, metrics, relations = summarize(
        json.loads(args.firefox_profile.read_text()), within=args.within
    )
    print(f"Weighted trace time: {total_ms:.3f} ms")
    print(
        f"WHNF or defeq coverage: {relations['eitherMs']:.3f} ms; "
        f"WHNF/defeq overlap: {relations['whnfAndDefEqMs']:.3f} ms; "
        f"WHNF without defeq: {relations['whnfWithoutDefEqMs']:.3f} ms"
    )
    print("| Trace node | Self ms | Covered ms | Sum of call-inclusive ms | Weighted slices |")
    print("| --- | ---: | ---: | ---: | ---: |")
    focus = [name for name in metrics if name in {"Meta.whnf", "Meta.isDefEq"}]
    ranked = sorted(metrics, key=lambda name: metrics[name]["coveredMs"], reverse=True)
    names = focus + [name for name in ranked if name not in focus][: args.top]
    for name in names:
        row = metrics[name]
        print(
            f"| {name} | {row['selfMs']:.3f} | {row['coveredMs']:.3f} | "
            f"{row['inclusiveCallMs']:.3f} | {int(row['slices'])} |"
        )


if __name__ == "__main__":
    main()
