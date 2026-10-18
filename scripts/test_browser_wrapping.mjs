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
  // The inherited KdV weak-derivative condition exposed an unbreakable text
  // atom in a compact scope. A long binder also needs the same fallback.
  const weakDerivative = String.raw`D_xu(\cdot,t)\text{ is the weak derivative of }u(\cdot,t)\text{ in }\mathbb R`;
  const compact = fixturePlan([{id: 'KdVData.weakDerivative', displayBody: {
    kind: 'scope', label: 'For every', bindings: [{id: 't', formula: {tex: 't \\in \\mathbb R'}}],
    compactBody: true, body: {kind: 'formula', expr: {tex: weakDerivative,
      fragments: [{kind: 'reference', target: {id: '8', declaration: 'KdV.weakDerivative'},
        children: [{kind: 'text', tex: weakDerivative}]}]}}
  }}, {id: 'WideBinder', displayBody: {
    kind: 'scope', label: 'For every', bindings: [{id: 'f', formula: {
      tex: String.raw`f\in\operatorname{AnIndivisibleMathematicalSpaceWhoseNameExceedsTheNarrowHost}`}}],
    body: {kind: 'formula', expr: {tex: 'f=f'}}
  }}]);
  const moments = fixturePlan([{id: 'MomentBounds', displayBody: {
    kind: 'scope', label: 'There exists', continuation: 'such that', joinNextScope: true,
    bindings: [{id: 'C', formula: {tex: 'C \\geq 1'}}], body: {
      kind: 'scope', label: 'For every', continuation: 'the following hold',
      bindings: [{id: 'epsilon', formula: {tex: '\\varepsilon \\in \\mathbb R'}}],
      body: {kind: 'group', role: 'sequence', label: '', children: [
        {kind: 'formula', expr: {tex: 'a(\\varepsilon) \\leq C'}},
        {kind: 'formula', expr: {tex: 'b(\\varepsilon) \\leq C'}},
      ]}
    }
  }}]);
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
    await page.setContent('<div id="mount"></div>');
    await page.addScriptTag({path: bundle});
    const compactResult = await page.evaluate(plan => {
      const activations = [];
      const mounted = window.LeanPrintRuntime.mountLeanPrint(document.querySelector('#mount'), plan,
        {onActivate: target => activations.push(target.declaration)});
      const root = mounted.root;
      root.querySelector('[data-lean-ref="8"]').dispatchEvent(new MouseEvent('click', {bubbles: true}));
      const overflowing = [...root.querySelectorAll('.logic-scope')]
        .filter(e => e.scrollWidth > e.clientWidth + 2);
      const reachable = overflowing.every(scope => {
        scope.scrollLeft = scope.scrollWidth;
        return [...scope.querySelectorAll('.katex-html')].every(math =>
          math.getBoundingClientRect().right <= scope.getBoundingClientRect().right + 2);
      });
      return {pageWidth: document.documentElement.scrollWidth, viewport: innerWidth,
        overflowing: overflowing.length, reachable, activations,
        formulas: mounted.trace.filter(e => e.kind === 'formula').map(e => e.tex)};
    }, compact);
    assert.ok(compactResult.pageWidth <= compactResult.viewport + 2,
      `A compact scope escapes the ${width}px viewport`);
    if (width === 360)
      assert.ok(compactResult.overflowing > 0, 'The wide atom must exercise the scroll fallback');
    assert.equal(compactResult.reachable, true, 'The end of an indivisible formula remains reachable');
    assert.deepEqual(compactResult.activations, ['KdV.weakDerivative']);
    assert.ok(compactResult.formulas.includes(weakDerivative));
    await page.setContent('<div id="mount"></div>');
    await page.addScriptTag({path: bundle});
    const introduction = await page.evaluate(plan => {
      const mounted = window.LeanPrintRuntime.mountLeanPrint(document.querySelector('#mount'), plan);
      const root = mounted.root;
      const headers = [...root.querySelectorAll('.logic-binders')];
      const group = root.querySelector('.logic-group').getBoundingClientRect();
      return {pageWidth: document.documentElement.scrollWidth, viewport: innerWidth,
        headers: headers.map(header => header.getBoundingClientRect().top),
        listBelow: group.top >= Math.max(...headers.map(header => header.getBoundingClientRect().bottom)) - 2,
        branches: root.querySelectorAll('.logic-branch').length,
        labels: mounted.trace.filter(event => event.kind === 'scope').map(event => event.label),
        formulas: mounted.trace.filter(event => event.kind === 'formula').map(event => event.tex)};
    }, moments);
    assert.ok(introduction.pageWidth <= introduction.viewport + 2);
    assert.equal(introduction.listBelow, true, 'Joined introductions must retain a block condition list');
    assert.equal(introduction.branches, 2);
    assert.deepEqual(introduction.labels, ['There exists', 'For every']);
    assert.equal(introduction.formulas.length, 4);
    if (width === 700)
      assert.ok(Math.abs(introduction.headers[0] - introduction.headers[1]) < 2,
        'A short quantified introduction should share one header line');
  }
  console.log('Reference-aware wrapping, atomic fractions and navigation passed at 700px and 360px.');
} finally {
  await browser?.close();
  fs.rmSync(scratch, {recursive: true, force: true});
}
