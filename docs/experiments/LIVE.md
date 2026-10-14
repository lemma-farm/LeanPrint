# Bounded live compilation and verified result envelopes

Implementation: `web/live.ts`, `web/lean-compiler.ts`. Tests:
`web/test_live.ts` and `web/test_live_integration.ts`.

## Scheduling and publication

`LivePlanClient` owns one running compiler job and at most one pending request.
A new request aborts the running job and replaces the pending request, resolving
superseded queued requests as unpublished. Aborting does not release the running
slot: it remains occupied until the compiler promise settles. A compiler that
ignores cancellation cannot produce an unbounded queue of running work. A compiler
that never settles blocks that view; hosts can terminate a worker/process, but
cannot safely declare its work stopped merely because a signal was sent.

Every request copies and freezes its source snapshot. Source SHA-256 is recomputed
from the exact UTF-8 buffer before compilation. The compiler returns a versioned
`CompilerResult` envelope containing its consumed snapshot, request digest and
plan. The digest binds URI, session, document version, source digest, selection,
profile, dependency identity and generation in a fixed field order. The client
checks the returned snapshot and digest, copies the returned plan and deeply
freezes it, then rechecks currency immediately before synchronous publication.
A bare plan is rejected. Old errors/results are suppressed; current errors reject
the request and release its slot, allowing the next queued request to proceed.

`invalidate()` clears pending publication and queued work while retaining the slot
of any still-running compiler. Reopening a document uses a new session; decreasing
versions within the same URI/session are rejected. Profile, import identity and
selection changes generate new requests even if the editor version is unchanged.

## Actual Lean integration

`createLeanCompiler` binds a Node host service to an immutable profile ID, pretty
or reference export mode, Lean executable/search path and dependency identity
files. It hashes those files when configuring the service and checks them before
and after compilation. The configured identity replaces untrusted request context
in the compiler-side envelope; a request for another context is rejected.
Deployment must supply the complete build identity of permitted imports. The
repository's build stamps include transitive dependencies; the test additionally
hashes the actual `.olean` bytes of its private imported fixture module.

The adapter sends the exact unsaved buffer to Lean's public `--stdin` entry point.
It appends a native `#export_document plan` control command with a safely escaped
owned temporary output path. The supplied buffer must import `LeanPrint.Compile`
and select its declarations using native attributes/commands. This adapter accepts
`selectionKey: "document"`; it does not infer declaration selections or
mathematical transformations from source strings. Lean performs elaboration,
interpretation, plan construction and validation. The adapter checks the returned
schema before enveloping the result.

No source buffer is written to disk. Output lives in one task-owned temporary
directory removed on success, error or cancellation. The transport retains the
editor URI, while Lean's source origin remains its actual stdin input; the adapter
does not fabricate a disk-file source range. Aborted processes receive termination,
then a forced kill if necessary. The promise settles after process close, so a
cancelled process cannot outlive a scheduler slot that was already reused.

Digests prevent accidental mixing of requests, responses and configured compiler
contexts. They do not prove that arbitrary untrusted compiler code implemented
its claimed semantics; the compiler service and its dependency manifest remain
part of the trusted implementation boundary.

## Verification

Run the fast browser-transport tests with:

```sh
node --test web/test_live.ts
```

Seven tests pass: 100 requests with cancellation-ignoring work reach a maximum of
one active compiler and retain only the newest pending request; source/envelope
identity mismatches are rejected; input/output snapshots are immutable; selection,
profile, dependency and session changes invalidate old work; explicit invalidation
clears queued work; compiler/publisher exceptions recover; stale exceptions do not
block the next request.

The real compiler integration uses already-built repository artifacts read-only:

```sh
node --test web/test_live_integration.ts
```

Its fixture compiles unsaved source whose content differs from a real disk file,
delays an actual Lean response until a newer request exists, checks that only the
new buffer publishes and that disk contents remain unchanged, switches real
pretty/reference profiles, changes and recompiles a tiny imported module in its
own temporary directory, rejects the stale dependency context, and verifies
recovery after a real Lean elaboration error. It never runs a shared project build.
The test fails if the required compiler artifacts are absent or change during its
run; build them through the normal coordinated build first.

The seven transport tests and full `npm test --prefix web` suite (thirteen tests)
passed on 14 October 2026 with Node 24.20.0. The coordinated real integration run
against the compiler's read-only checkpoint passed in 7.69 seconds with Lean
4.35.0-rc2; dependency checks passed before and after every compilation. An earlier
run during shared artifact rebuilding encountered a Lean subprocess SIGSEGV and
is excluded from acceptance evidence; its cause was not established. These
test-run durations are not responsiveness benchmarks.

An additional accepted mathematical unsaved-buffer request produced
`output/acceptance/live-plan.json` (schema 3, one declaration) and
`output/acceptance/live-snapshot.json` for browser projection. It passed through
the actual stdin compiler and live gate with `mathematics-pretty-v1`, including
a declaration-local displayed parameter name, and retained the configured
dependency fingerprint in its immutable snapshot.

This experiment establishes transport/compiler behavior. Editor UI integration,
whole-document interaction and responsiveness measurements are separate gates.
