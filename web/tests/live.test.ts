import test from 'node:test';
import assert from 'node:assert/strict';
import {LivePlanClient, StaleVersionError, SnapshotMismatchError, compilerResult,
  sourceHash, type SourceSnapshot, type RequestSnapshot, type CompilerResult} from '../live.ts';

async function source(version: number, extra: Partial<SourceSnapshot> = {}): Promise<SourceSnapshot> {
  const sourceText = `theorem x${version}`;
  const value = {uri: 'file:///Sample.lean', session: 'open-1', version, sourceText,
    sourceHash: '', selectionKey: 'document', profile: 'core', dependencyFingerprint: 'imports-1', ...extra};
  value.sourceHash = await sourceHash(value.sourceText);
  return value;
}
const deferred = <T>() => {
  let resolve!: (value: T) => void;
  let reject!: (error: Error) => void;
  const promise = new Promise<T>((yes, no) => {resolve = yes; reject = no;});
  return {promise, resolve, reject};
};
type Plan = {schema: number; nested: {value: number}};
const plan = (value = 1): Plan => ({schema: 3, nested: {value}});

test('cancellation-ignoring compiler is bounded to one active and newest pending', async () => {
  const gate = new LivePlanClient<Plan>();
  const started = deferred<void>();
  const blocked = deferred<CompilerResult<Plan>>();
  let firstSnapshot!: RequestSnapshot;
  let running = 0, maximum = 0, calls = 0;
  const published: number[] = [];
  const first = gate.request(await source(1), async snapshot => {
    calls++; running++; maximum = Math.max(maximum, running);
    firstSnapshot = snapshot; started.resolve();
    try { return await blocked.promise; } finally { running--; }
  }, result => published.push(result.plan.nested.value));
  await started.promise;
  const requests: Promise<boolean>[] = [];
  for (let version = 2; version <= 100; version++) {
    requests.push(gate.request(await source(version), async snapshot => {
      calls++; running++; maximum = Math.max(maximum, running);
      try { return await compilerResult(snapshot, plan(snapshot.version)); } finally { running--; }
    }, result => published.push(result.plan.nested.value)));
  }
  assert.equal(calls, 1, 'abort must not release a running compiler slot');
  assert.deepEqual(gate.workload, {running: 1, pending: 1});
  assert.deepEqual(await Promise.all(requests.slice(0, -1)), Array(98).fill(false));
  blocked.resolve(await compilerResult(firstSnapshot, plan(1)));
  assert.equal(await first, false);
  assert.equal(await requests.at(-1), true);
  assert.equal(maximum, 1);
  assert.equal(calls, 2);
  assert.deepEqual(published, [100]);
  assert.deepEqual(gate.workload, {running: 0, pending: 0});
});

test('source bytes and compiler response identity are verified', async () => {
  const gate = new LivePlanClient<Plan>();
  let calls = 0;
  const malformed = {...await source(1), sourceHash: 'not-a-digest'};
  await assert.rejects(gate.request(malformed, async snapshot => {
    calls++; return compilerResult(snapshot, plan());
  }, () => assert.fail('bad source published')), SnapshotMismatchError);
  assert.equal(calls, 0);
  const alterations = [
    {profile: 'other'}, {dependencyFingerprint: 'other'}, {selectionKey: 'other'},
    {generation: 999}, {uri: 'file:///Other.lean'}, {version: 99}, {session: 'other'},
    {sourceText: 'another buffer', sourceHash: await sourceHash('another buffer')},
  ];
  for (const [index, alteration] of alterations.entries()) {
    await assert.rejects(gate.request(await source(index + 2), async snapshot =>
      compilerResult({...snapshot, ...alteration}, plan()),
    () => assert.fail('foreign snapshot published')), SnapshotMismatchError);
  }
  await assert.rejects(gate.request(await source(20), async snapshot => ({
    ...await compilerResult(snapshot, plan()), requestHash: 'forged',
  }), () => assert.fail('bad request hash published')), SnapshotMismatchError);
  await assert.rejects(gate.request(await source(21), async () => plan() as never,
    () => assert.fail('bare plan published')), SnapshotMismatchError);
});

test('publication owns immutable copies of source, envelope and nested plan', async () => {
  const gate = new LivePlanClient<Plan>();
  const input = await source(1);
  const started = deferred<void>();
  const release = deferred<void>();
  const mutable = plan();
  const pending = gate.request(input, async snapshot => {
    assert.ok(Object.isFrozen(snapshot));
    started.resolve(); await release.promise;
    return compilerResult(snapshot, mutable);
  }, result => {
    assert.equal(result.snapshot.sourceText, 'theorem x1');
    assert.ok(Object.isFrozen(result));
    assert.ok(Object.isFrozen(result.snapshot));
    assert.ok(Object.isFrozen(result.plan.nested));
    assert.equal(result.plan.nested.value, 1);
  });
  input.sourceText = 'mutated';
  await started.promise;
  release.resolve();
  assert.equal(await pending, true);
  mutable.nested.value = 42;
  assert.equal(gate.snapshot?.sourceText, 'theorem x1');
});

test('selection, profile, dependency and session changes invalidate pending work', async () => {
  for (const change of [{selectionKey: 'other'}, {profile: 'other'},
    {dependencyFingerprint: 'imports-2'}, {session: 'reopened', version: 0}]) {
    const gate = new LivePlanClient<Plan>();
    const started = deferred<void>();
    const release = deferred<void>();
    const commits: SourceSnapshot[] = [];
    const old = gate.request(await source(3), async snapshot => {
      started.resolve(); await release.promise;
      return compilerResult(snapshot, plan());
    }, result => commits.push(result.snapshot));
    await started.promise;
    const fresh = await source(3, change);
    const next = gate.request(fresh, snapshot => compilerResult(snapshot, plan(2)),
      result => commits.push(result.snapshot));
    release.resolve();
    assert.equal(await old, false);
    assert.equal(await next, true);
    assert.equal(commits.length, 1);
    assert.equal(commits[0].profile, fresh.profile);
    assert.equal(commits[0].dependencyFingerprint, fresh.dependencyFingerprint);
    if (!change.session)
      await assert.rejects(gate.request(await source(2), snapshot => compilerResult(snapshot, plan()),
        () => {}), StaleVersionError);
  }
});

test('invalidation cancels both queue positions without releasing uncooperative work', async () => {
  const gate = new LivePlanClient<Plan>();
  const started = deferred<void>();
  const release = deferred<void>();
  const first = gate.request(await source(1), async snapshot => {
    started.resolve(); await release.promise;
    return compilerResult(snapshot, plan());
  }, () => assert.fail('invalidated result published'));
  await started.promise;
  const pending = gate.request(await source(2), () => assert.fail('invalidated queue ran'), () => {});
  gate.invalidate();
  assert.equal(await pending, false);
  assert.equal(gate.snapshot, undefined);
  assert.deepEqual(gate.workload, {running: 1, pending: 0});
  release.resolve();
  assert.equal(await first, false);
  assert.deepEqual(gate.workload, {running: 0, pending: 0});
  assert.equal(await gate.request(await source(3), snapshot => compilerResult(snapshot, plan()), () => {}), true);
});

test('compiler and publish exceptions reject current request and permit recovery', async () => {
  const gate = new LivePlanClient<Plan>();
  await assert.rejects(gate.request(await source(1), async () => { throw new Error('compiler failed'); },
    () => {}), /compiler failed/);
  await assert.rejects(gate.request(await source(2), snapshot => compilerResult(snapshot, plan()),
    () => { throw new Error('publisher failed'); }), /publisher failed/);
  assert.equal(await gate.request(await source(3), snapshot => compilerResult(snapshot, plan()), () => {}), true);
  assert.deepEqual(gate.workload, {running: 0, pending: 0});
});

test('a stale compiler exception is suppressed and newest queued request starts', async () => {
  const gate = new LivePlanClient<Plan>();
  const started = deferred<void>(), release = deferred<void>();
  const old = gate.request(await source(1), async () => {
    started.resolve(); await release.promise; throw new Error('stale failure');
  }, () => assert.fail('failed request published'));
  await started.promise;
  const next = gate.request(await source(2), snapshot => compilerResult(snapshot, plan()), () => {});
  release.resolve();
  assert.equal(await old, false);
  assert.equal(await next, true);
});
