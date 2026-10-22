import test from 'node:test';
import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {mkdtemp, readFile, writeFile, rm, access, mkdir} from 'node:fs/promises';
import {tmpdir} from 'node:os';
import {join, resolve, delimiter} from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';
import {LivePlanClient, sourceHash, SnapshotMismatchError, type SourceSnapshot,
  type CompilerResult} from '../../live.ts';
import {createLeanCompiler, CompilerContextChangedError, type LeanPlan} from '../../lean-compiler.ts';

const root = resolve(fileURLToPath(new URL('../../..', import.meta.url)));
const deferred = <T>() => {
  let resolve!: (value: T) => void;
  let reject!: (error: unknown) => void;
  const promise = new Promise<T>((yes, no) => {resolve = yes; reject = no;});
  return {promise, resolve, reject};
};

/** Uses existing compiler artifacts read-only; never invokes a build. */
test('Lean stdin consumes unsaved snapshots, invalidates contexts, and recovers', {timeout: 120_000}, async () => {
  const build = join(root, '.local/build/lib/lean');
  await access(join(build, 'LeanPrint/Compile.olean'));
  const environment = JSON.parse(execFileSync('python3', ['scripts/build.py', '--env'],
    {cwd: root, encoding: 'utf8'}));
  const scratch = await mkdtemp(join(tmpdir(), 'leanprint-live-fixture-'));
  try {
    const sourcePath = join(scratch, 'Unsaved.lean');
    const disk = 'def diskOnly : Nat := 7\n';
    await writeFile(sourcePath, disk);
    // One tiny fixture module is compiled into this owned temporary directory.
    // No dependency tree or shared build output is copied or modified.
    await mkdir(join(scratch, 'LiveFixture'));
    const importSource = join(scratch, 'LiveFixture/Context.lean');
    const importIdentity = join(scratch, 'LiveFixture/Context.olean');
    const writeContext = async (value: number) => {
      await writeFile(importSource, `namespace LiveFixture\ndef contextValue : Nat := ${value}\nend LiveFixture\n`);
      execFileSync('lean', ['-R', scratch, '-o', importIdentity, importSource],
        {cwd: root, env: {...process.env, LEAN_PATH: environment.LEAN_PATH}});
    };
    await writeContext(1);
    const options = {cwd: root, leanPath: scratch + delimiter + environment.LEAN_PATH, profile: 'pretty-v1',
      mode: 'pretty' as const, dependencyIdentityFiles: [join(root, 'lean-toolchain'),
        join(build, 'LeanPrint/Compile.sha256'), join(build, 'LeanTeX/Builtins.sha256'), importIdentity]};
    const compiler = await createLeanCompiler(options);
    const buffer = (name: string, extraImport = '') =>
      `import LeanPrint.Compile\nimport LeanTeX.Builtins\n${extraImport}`
      + `@[tex] theorem ${name} (n : Nat) : n = n := rfl\n`;
    const input = async (version: number, sourceText: string,
      context = compiler.context): Promise<SourceSnapshot> => ({
      uri: pathToFileURL(sourcePath).href, session: 'unsaved-session', version,
      sourceText, sourceHash: await sourceHash(sourceText), selectionKey: 'document', ...context,
    });
    const gate = new LivePlanClient<LeanPlan>();
    const compiledOld = deferred<void>(), releaseOld = deferred<void>();
    let firstResponse: CompilerResult<LeanPlan> | undefined;
    const published: string[] = [];
    // Intentionally ignore cancellation after real Lean completes, simulating
    // a delayed transport that delivers an obsolete compiler response.
    const old = gate.request(await input(1, buffer('obsoleteBuffer')), async snapshot => {
      firstResponse = await compiler.compile(snapshot, new AbortController().signal);
      compiledOld.resolve(); await releaseOld.promise;
      return firstResponse;
    }, result => published.push(JSON.stringify(result.plan)));
    // An unavailable/broken compiler fails promptly instead of leaving the
    // fixture waiting for its "compiled" latch until the test timeout.
    void old.catch(compiledOld.reject);
    await compiledOld.promise;
    assert.ok(firstResponse);
    assert.match(JSON.stringify(firstResponse.plan), /obsoleteBuffer/);
    const newest = gate.request(await input(2, buffer('currentBuffer')), compiler.compile,
      result => published.push(JSON.stringify(result.plan)));
    assert.deepEqual(gate.workload, {running: 1, pending: 1});
    releaseOld.resolve();
    assert.equal(await old, false);
    assert.equal(await newest, true);
    assert.equal(published.length, 1);
    assert.match(published[0], /currentBuffer/);
    assert.doesNotMatch(published[0], /obsoleteBuffer|diskOnly/);
    assert.equal(await readFile(sourcePath, 'utf8'), disk, 'unsaved buffer must not overwrite disk');

    // Same editor version with a different actual compiler profile is fresh.
    const reference = await createLeanCompiler({...options, profile: 'reference-v1', mode: 'reference'});
    assert.notEqual(reference.context.dependencyFingerprint, compiler.context.dependencyFingerprint);
    let referencePlan = '';
    assert.equal(await gate.request(await input(2, buffer('currentBuffer'), reference.context),
      reference.compile, result => { referencePlan = JSON.stringify(result.plan); }), true);
    assert.match(referencePlan, /currentBuffer/);
    assert.notEqual(referencePlan, published[0]);
    await assert.rejects(reference.compile({...await input(2, buffer('currentBuffer')), generation: 100},
      new AbortController().signal), SnapshotMismatchError);

    // Changing an imported dependency identity invalidates a configured service
    // even if the editor version/source text have not changed.
    await writeContext(2);
    await assert.rejects(gate.request(await input(3, buffer('dependencyChanged')), compiler.compile,
      () => assert.fail('stale compiler context published')), CompilerContextChangedError);
    const changed = await createLeanCompiler(options);
    assert.notEqual(changed.context.dependencyFingerprint, compiler.context.dependencyFingerprint);
    assert.equal(await gate.request(await input(3,
      'import LeanPrint.Compile\nimport LeanTeX.Builtins\nimport LiveFixture.Context\n'
      + '@[tex] theorem dependencyChanged : LiveFixture.contextValue = 2 := rfl\n', changed.context), changed.compile,
    result => assert.match(JSON.stringify(result.plan), /dependencyChanged/)), true);

    // A real Lean elaboration error does not poison the scheduler or next job.
    await assert.rejects(gate.request(await input(4,
      'import LeanPrint.Compile\n@[tex] theorem broken : False := by exact True.intro\n', changed.context),
    changed.compile, () => assert.fail('invalid source published')), /Lean failed/);
    assert.equal(await gate.request(await input(5, buffer('recovered'), changed.context), changed.compile,
      result => assert.match(JSON.stringify(result.plan), /recovered/)), true);
    assert.equal(await readFile(sourcePath, 'utf8'), disk);
    assert.deepEqual(gate.workload, {running: 0, pending: 0});
  } finally {
    await rm(scratch, {recursive: true, force: true});
  }
});
