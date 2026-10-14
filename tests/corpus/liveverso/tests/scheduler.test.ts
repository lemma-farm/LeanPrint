import { test } from 'node:test';
import assert from 'node:assert/strict';
import { LatestScheduler } from '../src/scheduler';
const tick = (ms = 5) => new Promise(r => setTimeout(r, ms));
test('drops stale results even during the debounce window, and bounds the queue', async () => {
  const pending: ((value: string) => void)[] = [], calls: number[] = [], published: string[] = [];
  const s = new LatestScheduler<number, string>(n => { calls.push(n); return new Promise(r => pending.push(r)); }, r => published.push(r), e => { throw e; }, () => 20);
  s.schedule(1, true); await tick();
  s.schedule(2); s.schedule(3); s.schedule(4);
  pending[0]('old'); await tick(); assert.deepEqual(published, []);
  await tick(30); assert.deepEqual(calls, [1, 4]);
  pending[1]('current'); await tick(); assert.deepEqual(published, ['current']); s.dispose();
});
test('disposal and file switches prevent late publication', async () => {
  let resolve!: (n: number) => void; let published = false;
  const s = new LatestScheduler<number, number>(() => new Promise(r => resolve = r), () => { published = true; }, () => {}, () => 0);
  s.schedule(1); await tick(); s.dispose(); resolve(1); await tick(); assert.equal(published, false);
});
