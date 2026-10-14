import { test } from 'node:test';
import assert from 'node:assert/strict';
import * as fs from 'node:fs/promises';
import * as path from 'node:path';
import * as os from 'node:os';
import { prepareRuntime, executableName, leanEnvironment } from '../src/runtime';

test('first-run setup repairs interrupted builds and rebuilds changed bundled sources', async () => {
  const scratch = await fs.mkdtemp(path.join(os.tmpdir(), 'liveverso-setup-test-'));
  try {
    const extension = path.join(scratch, 'extension'), storage = path.join(scratch, 'storage');
    const files = ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json', 'Main.lean', 'PrintEnv.lean', 'LiveVerso/Fast.lean', 'LiveVerso/Exact.lean'];
    await fs.mkdir(path.join(extension, 'backend/LiveVerso'), { recursive: true });
    for (const f of files) await fs.copyFile(path.join('backend', f), path.join(extension, 'backend', f));
    let builds = 0;
    const runner = async (_command: string, _args: string[], opts: { cwd: string }): Promise<string> => {
      builds++;
      await fs.mkdir(path.join(opts.cwd, '.lake/build/bin'), { recursive: true });
      await fs.mkdir(path.join(opts.cwd, '.lake/build/lib/lean/LiveVerso'), { recursive: true });
      await fs.writeFile(path.join(opts.cwd, '.lake/build/bin', executableName()), 'test executable');
      await fs.writeFile(path.join(opts.cwd, '.lake/build/lib/lean/LiveVerso/Exact.olean'), 'test module');
      return '';
    };
    const root = await prepareRuntime(extension, storage, () => {}, undefined, runner);
    assert.equal(builds, 1);
    await prepareRuntime(extension, storage, () => {}, undefined, runner); assert.equal(builds, 1);
    await fs.rm(path.join(root, '.lake/build/lib/lean/LiveVerso/Exact.olean'));
    await prepareRuntime(extension, storage, () => {}, undefined, runner); assert.equal(builds, 2, 'partial build must be repaired');
    await fs.appendFile(path.join(extension, 'backend/Main.lean'), '\n-- updated release\n');
    await prepareRuntime(extension, storage, () => {}, undefined, runner); assert.equal(builds, 3, 'updated sources must rebuild');
    await fs.appendFile(path.join(extension, 'backend/Main.lean'), '\n-- another release\n');
    await assert.rejects(prepareRuntime(extension, storage, () => {}, undefined, async () => { throw new Error('Build interrupted'); }), /Build interrupted/);
    await prepareRuntime(extension, storage, () => {}, undefined, runner); assert.equal(builds, 4, 'failed source update must retry even when old artifacts remain');
    assert.equal(await fs.readFile(path.join(root, 'PrintEnv.lean'), 'utf8'), await fs.readFile('backend/PrintEnv.lean', 'utf8'));
  } finally { await fs.rm(scratch, { recursive: true, force: true }); }
});


test('environment discovery uses concurrent probes and preserves project resolution and toolchain checks', async () => {
  const scratch = await fs.mkdtemp(path.join(os.tmpdir(), 'liveverso-env-test-'));
  try {
    const root = path.join(scratch, 'project'), runtime = path.join(scratch, 'backend');
    await fs.mkdir(root); await fs.mkdir(runtime);
    await fs.writeFile(path.join(root, 'lakefile.toml'), '');
    let calls = 0, concurrent = 0, maximum = 0;
    let mismatch = false;
    const runner = async (_command: string, args: string[], opts: { cwd: string }) => {
      assert.equal(args.at(-1), '--probe');
      calls++; maximum = Math.max(maximum, ++concurrent);
      await new Promise(resolve => setTimeout(resolve, 5));
      concurrent--;
      return [path.join(scratch, 'lean'), mismatch && opts.cwd === root ? 'other' : 'same', '.lake/lib', 'src'].join('\0');
    };
    const env = await leanEnvironment(root, runtime, runner);
    assert.equal(calls, 2); assert.equal(maximum, 2);
    assert.deepEqual(env.env.LEAN_PATH?.split(path.delimiter), [path.join(root, '.lake/lib'), path.join(runtime, '.lake/lib')]);
    assert.deepEqual(env.env.LEAN_SRC_PATH?.split(path.delimiter), [path.join(root, 'src'), path.join(runtime, 'src')]);
    mismatch = true;
    await assert.rejects(leanEnvironment(root, runtime, runner), /project uses other/);
    await assert.rejects(leanEnvironment(root, runtime, async () => 'broken'), /Invalid Lean environment probe/);
    calls = 0; mismatch = false;
    await leanEnvironment(runtime, runtime, runner); assert.equal(calls, 1);
  } finally { await fs.rm(scratch, { recursive: true, force: true }); }
});
