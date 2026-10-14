import { test } from 'node:test';
import assert from 'node:assert/strict';
import * as fs from 'node:fs/promises';
import * as os from 'node:os';
import * as path from 'node:path';
import { prepareSemanticRuntime } from '../src/semanticRuntime';
import type { runProcess } from '../src/process';

test('adapter builds share dependencies, bound concurrency and invalidate transitive imports', async () => {
  const scratch = await fs.mkdtemp(path.join(os.tmpdir(), 'liveverso-build-test-'));
  try {
    const printer = path.join(scratch, 'printer');
    await fs.mkdir(path.join(printer, 'LeanPrint'), {recursive: true});
    await fs.mkdir(path.join(scratch, 'integrations'));
    await fs.writeFile(path.join(printer, 'SHARED.json'), JSON.stringify({api: 1, mathematics: 'Root'}));
    await fs.writeFile(path.join(printer, 'LeanPrint/Export.lean'), '-- contract marker');
    for (const [name, text] of Object.entries({Root: 'import Left Right', Left: 'import Base', Right: 'import Base', Base: '-- base'}))
      await fs.writeFile(path.join(printer, `${name}.lean`), text);
    await fs.writeFile(path.join(scratch, 'integrations/Semantic.lean'), 'import Root');
    let active = 0, peak = 0;
    const compiled: string[] = [];
    let fail = false;
    const runner: typeof runProcess = async (_command, argv, options) => {
      if (argv.includes('--probe')) return `${path.join(scratch, 'lean')}\0test-version\0${scratch}\0${scratch}`;
      const output = argv[argv.indexOf('-o') + 1], input = argv.at(-1)!;
      const module = path.basename(input, '.lean');
      const contents = await fs.readFile(input, 'utf8');
      for (const dependency of contents.startsWith('import ') ? contents.split('\n')[0].slice(7).split(' ') : [])
        assert.ok(await fs.stat(path.join(path.dirname(output), dependency + '.olean')).catch(() => undefined), `${module} started before ${dependency}`);
      peak = Math.max(peak, ++active);
      compiled.push(module);
      try {
        await new Promise(resolve => setTimeout(resolve, 20));
        await fs.writeFile(output, 'partial');
        if (fail && module === 'Left') throw new Error('Compiler failure');
        options.signal?.throwIfAborted();
        await fs.writeFile(output, contents);
      } finally {--active;}
      return '';
    };
    const options = {root: scratch, runtime: scratch, extension: scratch, storage: scratch, leanPrintPath: printer, log: () => {}, runner};
    const initial = await prepareSemanticRuntime(options);
    assert.equal(peak, 2);
    assert.equal(compiled.filter(m => m === 'Base').length, 1);
    assert.ok(compiled.indexOf('Base') < compiled.indexOf('Left'));
    assert.ok(compiled.indexOf('Right') < compiled.indexOf('Root'));
    compiled.length = 0;
    assert.equal((await prepareSemanticRuntime(options)).fingerprint, initial.fingerprint);
    assert.equal(compiled.length, 0);
    await fs.writeFile(path.join(printer, 'Base.lean'), '-- changed base');
    assert.notEqual((await prepareSemanticRuntime(options)).fingerprint, initial.fingerprint);
    assert.equal(compiled.length, 5);
    fail = true;
    await fs.writeFile(path.join(printer, 'Left.lean'), 'import Base\n-- broken');
    await assert.rejects(prepareSemanticRuntime(options), /Compiler failure/);
    assert.equal(active, 0, 'failed setup settles all running compilers');
    fail = false;
    compiled.length = 0;
    await fs.writeFile(path.join(printer, 'Left.lean'), 'import Base');
    await prepareSemanticRuntime(options);
    assert.ok(compiled.includes('Left'), 'reverting source must not reuse a partially overwritten olean');
    await fs.writeFile(path.join(printer, 'Base.lean'), 'import Root');
    await assert.rejects(prepareSemanticRuntime(options), /Cyclic adapter imports/);
    await fs.writeFile(path.join(printer, 'Base.lean'), '-- base');
    await fs.writeFile(path.join(printer, 'Left.lean'), 'import Right');
    await fs.writeFile(path.join(printer, 'Right.lean'), 'import Left');
    await assert.rejects(prepareSemanticRuntime(options), /Cyclic adapter imports/,
      'a cycle between concurrently discovered siblings must fail without deadlocking');
  } finally { await fs.rm(scratch, {recursive: true, force: true}); }
});
