import { test } from 'node:test';
import assert from 'node:assert/strict';
import * as fs from 'node:fs/promises';
import * as path from 'node:path';
import * as os from 'node:os';
import { fullRender } from '../src/fullRender';
import { regions } from '../src/documents';

for (const fixture of ['Core', 'Standalone']) test(`native full Verso render: ${fixture}`, { timeout: 120000 }, async () => {
  const output = await fs.mkdtemp(path.join(os.tmpdir(), 'liveverso-test-'));
  try {
    const filename = path.resolve(`examples/${fixture}.lean`), text = await fs.readFile(filename, 'utf8');
    const result = await fullRender({ filename, text, root: path.resolve('backend'), runtime: path.resolve('backend'), output,
      region: regions(text)[0], timeoutMs: 110000, log: () => {} });
    const html = await fs.readFile(result, 'utf8');
    assert.match(html, /katex\/katex.js/);
    if (fixture === 'Core') { assert.match(html, /liveVersoExample/); assert.match(html, /data-lean-context/); }
    else { assert.match(html, /A checked example/); assert.match(html, /class="hl lean/); }
    assert.equal(await fs.readFile(filename, 'utf8'), text, 'must never save or rewrite the source');
  } finally { await fs.rm(output, { recursive: true, force: true }); }
});
