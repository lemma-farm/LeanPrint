/** Regression for formulas whose semantic reference wrappers previously
 * prevented all line breaking. Uses installed browser dependencies only. */
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {createRequire} from 'node:module';
import {spawnSync} from 'node:child_process';
import {fixturePlan} from '../web/test_fixtures.ts';
const root = path.resolve(import.meta.dirname, '..');
const require = createRequire(path.join(root, 'web/package.json'));
const {chromium} = require(process.env.PLAYWRIGHT_MODULE || 'playwright');
const scratch = fs.mkdtempSync(path.join(os.tmpdir(), 'leanprint-wrapping-'));
let browser;
try {
  const bundle = path.join(scratch, 'runtime.js');
  const build = spawnSync(process.execPath, [path.join(root, 'scripts/build_browser_runtime.mjs'), bundle],
    {env: process.env, encoding: 'utf8'});
  assert.equal(build.status, 0, build.stderr || build.stdout);
  const tex = String.raw`\|u\|^2 \leq a_1+a_2+a_3+a_4+a_5+a_6+a_7+a_8+a_9+a_{10}+\frac{b+c}{d+e}`;
  const plan = fixturePlan([{id: 'Estimate', displayBody: {kind: 'formula', expr: {tex,
    fragments: [{kind: 'reference', target: {id: '7', declaration: 'Example.estimate'},
      children: [{kind: 'text', tex}]}]}}}]);
  browser = await chromium.launch({headless: true, executablePath: process.env.PLAYWRIGHT_EXECUTABLE,
    args: ['--no-sandbox']});
  const page = await browser.newPage();
  for (const width of [700, 360]) {
    await page.setViewportSize({width, height: 900});
    await page.setContent('<div id="mount"></div>');
    await page.addScriptTag({path: bundle});
    const result = await page.evaluate(plan => {
      const activations = [];
      const mounted = window.LeanPrintRuntime.mountLeanPrint(document.querySelector('#mount'), plan,
        {onActivate: target => activations.push(target.declaration)});
      const root = mounted.root;
      const owner = root.querySelector('[data-lean-ref="7"]');
      owner.dispatchEvent(new MouseEvent('click', {bubbles: true}));
      const overflows = [...root.querySelectorAll('.formula,.math-with-fragments,.katex-display')]
        .filter(e => e.scrollWidth > e.clientWidth + 2).length;
      return {overflows, activations, breaks: root.querySelectorAll('wbr').length,
        brokenFraction: root.querySelectorAll('.mfrac wbr,.msupsub wbr').length,
        traceTex: mounted.trace.find(e => e.kind === 'formula').tex,
        markers: root.querySelectorAll('[data-lean-ref="7"]').length};
    }, plan);
    assert.equal(result.overflows, 0, `Formula exceeds its host at ${width}px`);
    assert.ok(result.breaks > 1);
    assert.equal(result.brokenFraction, 0);
    assert.deepEqual(result.activations, ['Example.estimate']);
    assert.equal(result.markers, 1);
    assert.equal(result.traceTex, tex);
  }
  console.log('Reference-aware wrapping, atomic fractions and navigation passed at 700px and 360px.');
} finally {
  await browser?.close();
  fs.rmSync(scratch, {recursive: true, force: true});
}
