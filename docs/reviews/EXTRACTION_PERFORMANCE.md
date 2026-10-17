# Extraction profiling and optimization

This follow-up to [the declaration measurements](DECLARATION_PERFORMANCE.md)
focuses on the existing compiler. The public presentation context, host API,
wire contract, PDF adapter and LiveVerso code are unchanged. Compiler changes
are Lean code plus standard Lake configuration; reports use Python's standard
library and Lean's existing profilers. No runtime dependency was added.

## Measured result

The combination of less repeated work and native core libraries reduced
extraction time by **85–87%** on the three large declarations. The
[portable record](EXTRACTION_PERFORMANCE.json) contains every sample, packet
hash, source hash, profiler result and the native commands. All numbers below
are medians of three observations, in milliseconds; names omit `NavierStokes`.
The record retains its original `experiments/performance/` paths and hashes as
historical evidence. The maintained benchmark sources now live under
`benchmarks/performance/`; the commands below use those current paths.

| Stage | FiniteResidual.Decomposition | FiniteCorrection.IsState | SignedMeanGain.NativeData |
| --- | ---: | ---: | ---: |
| Original extraction, interpreted | 1,403.4 | 1,145.6 | 668.4 |
| Optimized extraction, interpreted | 1,029.2 | 722.8 | 378.0 |
| Optimized extraction, native core | **213.3** | **161.9** | **86.5** |
| Original compiler total | 1,450.0 | 1,197.9 | 715.9 |
| Optimized compiler total, native core | **235.2** | **183.6** | **105.3** |
| Native planning and validation | 0.9 | 1.3 | 1.0 |
| Native JSON tree construction | 2.0 | 3.0 | 2.6 |
| JSON text serialization | 18.9 | 16.2 | 14.8 |
| Final packet bytes | 4,345,677 | 3,590,074 | 3,164,247 |

The original numbers are a fresh run of `ea3f75d`, before this task changed
source. Algorithmic changes alone reduce these observed extraction times by
27–43%; native execution of the core provides the larger additional gain.
Mathematical profiles still run interpreted. This is not a native build of
Mathlib. Packets retain their complete audit evidence and original wire format.

The public API's three final native packets are byte-identical to the final
interpreted packets. Comparison against the original compiler additionally
allows the fresh local-ID bijection described below. All comparisons passed.
Three samples on a shared machine do not isolate a speedup for every individual
edit: for example, the separate dispatch optimization's small profiler change
is insufficient to claim an independent wall-time improvement.

## What the profile changed

The initial working hypothesis included snapshot restoration, normalization and
legacy conversion. Measurements instead pointed to repeated printer work.
For `NavierStokes.FiniteResidual.Decomposition`, the separately instrumented
phase run measured approximately 1,518 ms in declaration printing, 0.93 ms in
snapshot restoration, 2.33 ms in scope assembly, and 5.80 ms in legacy conversion.
Replacing the bridge is therefore not the next large latency opportunity for
this workload.

Lean's built-in cumulative profiler, in an interpreted run, attributed 270 ms of exclusive time to the
mathematical profile's free-variable rule, 70 ms to filtering explicit
arguments, 50.5 ms to final TeX validation and 40.8 ms to argument telescope
classification. These category values identify hot spots; they do not sum to
the monotonic extraction time, and the profiler adds overhead. They must not
be added to the phase measurements.

A separate zero-threshold Lean trace, filtered to the measured extraction,
contained 1,528.98 ms of weighted time. Non-easy, uncached `Meta.whnf` nodes
covered 7.57 ms and `Meta.isDefEq` nodes 19.76 ms; their union was 24.65 ms
(1.61%), including 2.68 ms of overlap. `Meta.synthInstance` covered 39.94 ms.
These are coverage measurements, not invocation counts or a complete total for
normalization: fast/cached WHNF and untraced reductions are absent. Recursive
inclusive times double-count nested nodes; use the union when combining them.

## Changes and their boundaries

**Native execution.** The migration harness previously built only interpreted
artifacts. The dependency-free `LeanTeX` and `LeanPrint` libraries now enable
Lake's `precompileLibrary`, so Lake-driven consumers load native code for the
compiler/printer core. This does not enable `precompileModules` or require native
Mathlib compilation. `LeanTeX` is a glob-only library with no root module;
`roots = []` tells Lake to load it as a dynamic library without inventing a
missing root initializer. `LeanPrint` has an ordinary root initializer. Both
use Lean's standard loading and import APIs.

**Local names.** Previously, every variable occurrence printed all preceding
local names to count spelling collisions. `LeanPrint.LocalNames` computes the
collision ordinal for each binder in one pass and retains one index per printer
run. Reuse requires the same naming policy and the exact immutable environment,
local context and options snapshots. The keys retain those snapshots, so pointer
identity cannot hit a recycled address. Different snapshots conservatively
rebuild the index. The naming callback is restricted to a declaration and its
environment/options; it cannot depend on printer configuration or metavariables.
Only ordinals are cached. Requested names and semantic occurrence references are
still produced afresh. There is no global expression or rendered-TeX cache.

**Instance binders.** Dictionary qualification only needs to know which supplied
arguments have instance-implicit binders. It now uses Lean's cached
`getFunInfoNArgs`, under the same transparency setting, when that information
covers the entire applied arity. Dependent function-valued results and opaque
types can provide incomplete information; those cases retain the original
applied-telescope calculation. The actual binder annotation is used, rather
than treating every class-typed argument as an instance binder. Instance
synthesis, definitional equality and visible qualifiers remain in place.

**Dispatch.** The mathematical profile's `basicApp` first matches the constant name and
only then filters explicit arguments. The dynamic registration rule filters
them only in branches that use them. Rule registration, priority, scoped
overrides and fallback order are unchanged. This is a local reordering of work,
not a second registry or a duplicated list of supported names.

**Traversal.** TeX flattening and fallback-source collection use accumulators
instead of concatenating recursively produced suffixes. Final template-slot
validation traverses the exported evidence as a pure operation and enters the
elaborator only to report an error. It checks the same mathematical fields in
the same order and preserves the first diagnostic. Literal source and prose
are not interpreted as mathematical templates.

The per-expression printer also shares one flattened string between its
blank-output check and template validation, recomputing it only if fallback
replaces the output. Profiling hooks bypass Lean's monad-mapping wrapper when
profiling is disabled; detailed rule/category instrumentation remains opt-in.

Two smaller experiments constrain the claims. Accumulator traversal on 8,192
referenced leaves improved both left-associated and balanced trees and removed
the right-spine copying cost; those paired microbenchmarks do not establish an
end-to-end declaration speedup by themselves. A guarded template-slot checker
and a character scanner were both slower than the pinned existing implementation
on real packet strings, so neither was adopted. The retained experiment rotates
variant order and reads inputs through `IO.Ref` to prevent loop hoisting.

The final native profile leaves 33 ms in rebuilding local-name indices and
23.6 ms in requested base-name lookup for the largest case, out of a 256 ms
instrumented extraction. Caching pure base-name lookup results is a possible
next experiment, but its observed upper bound is much smaller than the native
execution gain. It was not added speculatively. Final TeX validation fell to
4.9 ms in that profile. Snapshot restoration is a lower priority for these
declarations; the traces do not provide evidence that normalization dominates,
although they do not measure every reduction.

## Reproduction and interpretation

First build the existing pinned mathematical dependencies, using the
[installation guide](../INSTALL.md). The repository's migration harness reuses
their artifacts without changing upstream projects:

```sh
LEANPRINT_BENCH_OUTPUT=output/performance-final \
  python3 scripts/build.py benchmarks/performance/DeclarationPhases.lean
LEANPRINT_BENCH_OUTPUT=output/extraction-profile-final \
  python3 scripts/build.py benchmarks/performance/ExtractionProfile.lean
python3 benchmarks/performance/report_extraction_profile.py \
  output/extraction-profile-final/extraction-profile.json
```

For the native-core measurement, build the two small shared libraries and use
the standard-module-setup experiment runner:

```sh
lake build LeanTeX:shared LeanPrint:shared
python3 benchmarks/performance/native_core.py \
  --output output/performance-native --report output/performance-native-command.json
```

This runner resolves matching core OLeans through `ModuleSetup.importArts` and
loads the two native libraries through `ModuleSetup.dynlibs`; remaining imports
use the migration harness's existing interpreted dependencies. It creates only
a temporary setup JSON file, removed on exit. It copies no modules or dependency
trees. Pass `benchmarks/performance/ExtractionProfile.lean` as its source to
collect phases, and pass `-Dprofiler=true -Dprofiler.threshold=1000` for a separate
instrumented run. The committed report contains the measured manual commands
and their exact setup manifests. The helper automates equivalent setup from the
current artifacts and writes its own command report; comparable source hashes
are needed to reproduce the recorded version.

For ordinary package consumers, use Lake's normal setup rather than this
experimental runner. `lake -v lean tests/compiler/DeclarationAPI.lean` passed
with automatic native loading after enabling `precompileLibrary`; its setup
contained the LeanTeX dynamic library and LeanPrint plugin. A custom persistent
worker must honor that same setup. Merely putting OLeans on `LEAN_PATH` does not
load their native implementations. See [installation](../INSTALL.md).

The phased experiment checks its result against the public compiler, outside
the measured samples. Use separate runs for profiler attribution:

```sh
LEANPRINT_PROFILE_CASE=0 LEANPRINT_PROFILE_REPEATS=1 \
LEANPRINT_PROFILE_VALIDATE=0 \
  python3 scripts/build.py benchmarks/performance/ExtractionProfile.lean \
  -Dprofiler=true -Dprofiler.threshold=1000
LEANPRINT_PROFILE_CASE=0 LEANPRINT_PROFILE_REPEATS=1 \
LEANPRINT_PROFILE_VALIDATE=0 \
  python3 scripts/build.py benchmarks/performance/ExtractionProfile.lean \
  -Dtrace.profiler=true -Dtrace.profiler.threshold=0 \
  -Dtrace.profiler.output=output/extraction-trace.json
python3 benchmarks/performance/report_trace_profile.py \
  output/extraction-trace.json --within LeanPrint.extraction
```

`LEANPRINT_PROFILE_CASE` chooses one of the three real declarations. Running one
case and one sample isolates native cumulative categories. Turn equivalence
validation off only after a validated run: otherwise its additional public and
instrumented extractions also contribute to the profiler table. Trace threshold
zero retains short nested nodes; positive thresholds reduce the file size but
make coverage less complete.

`DeclarationPhases.lean` times the public API with both profilers disabled.
Imports, owner elaboration/build, request/context capture, process startup,
transport and editor scheduling are excluded. The samples run in one process
on a shared machine. They are useful before/after observations, not a latency
SLA, an end-to-end editor measurement, or a tail-latency distribution.

`ComparePackets.lean` compares valid compiler packets structurally; it is not a
schema validator or a proof of mathematical equivalence. It permits only a
consistent bijection of generated local IDs in recognized identity fields;
plain and encoded references share that bijection. TeX, literal source,
declaration names, navigation occurrence numbers and every other value must
match exactly. Its negative controls reject identity merging, inconsistent
references, changed source, changed TeX and invented metadata identities.

The wire format still includes duplicated audit evidence. Large packets and
transport remain separate costs. A smaller interactive contract and measured
LiveVerso integration remain necessary before claiming seamless editing.

## Validation

The following checks passed against the optimized implementation:

- All three final native packets are byte-identical to the final interpreted
  packets. Nine comparisons across original, optimized and native runs passed
  the strict local-ID comparator; its 18 positive and negative controls passed.
- Compiler regressions cover local-name aliases, snapshot restoration, scoped
  attributes, options, changed local contexts, shadowing and fresh navigation
  occurrences; instance-binder classification; dispatch priority and partial
  templates; and TeX leaf/source order. Existing presentation-context,
  declaration API, compact-lambda, notation and instance-fidelity fixtures pass.
- The stable Lean-only corpus run checked 35 original fixtures. Twelve retain
  their reviewed historical diagnostics and have passing companion fixtures;
  CKN, HeldOut and invalid-template checks also passed. The report counts
  **38 passes, 12 superseded, zero failures**. Its overall status remains
  `blocked` because `--skip-python` deliberately omits the full gate's Python,
  bridge, layout and pagination work. This is not a full corpus acceptance run.
- 52 Node tests, 27 shared native/browser contract cases and 29 Chromium checks
  passed, as did 5 architecture checks, 32 corpus-integrity checks and the
  profile-isolation integration test.
- The native core build and ordinary `lake lean` consumer passed. The optional
  Verso executable rebuilt using existing dependencies, rendered the strict
  sample, and passed the physical two-fragment PDF embedding test with native
  core loading. Labels, PDF destinations and host numbering remain distinct.

The source fingerprint was stable throughout the final Lean corpus run. An
earlier attempt correctly failed that stability check when a Lake configuration
comment changed during the run; the stable rerun is the recorded result.
The full 469-page physical publication corpus was not rerun for this task.
Independent Astra and Sol reviews checked the cache boundaries, argument
classification, dispatch semantics, native loading and numerical claims.

The focused compiler tests can be rerun with the existing migration harness:

```sh
python3 scripts/build.py \
  tests/compiler/LocalNames.lean tests/compiler/AppliedBinderInfo.lean \
  tests/compiler/HeadFirstDispatch.lean tests/compiler/TexTraversal.lean \
  tests/compiler/PresentationContext.lean tests/compiler/DeclarationAPI.lean
python3 scripts/build.py tests/performance/PacketEquivalenceTests.lean
python3 scripts/run_corpus.py --skip-python --report output/performance-corpus.json
```

The last command intentionally returns status 2 for incomplete full-gate scope,
even when all selected Lean checks pass; inspect its counts and source stability.

LeanTeX and the inherited mathematical profile retain their existing
[attribution](../ATTRIBUTION.md). Profiling uses Lean's native profiling and
trace facilities; binder classification reuses Lean's function-information
cache rather than introducing another cache of expression types.
