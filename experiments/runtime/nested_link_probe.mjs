/** Nested typed references with links must keep all glyphs and valid anchors.
 * PLAYWRIGHT_MODULE=... node experiments/runtime/nested_link_probe.mjs
 */
import assert from 'node:assert/strict';
import path from 'node:path';
import {createRequire} from 'node:module';

const require = createRequire(import.meta.url);
const {chromium} = require(process.env.PLAYWRIGHT_MODULE || 'playwright');
const root = path.resolve(import.meta.dirname, '../..');
const ref = (id, tex) => ({kind: 'reference', target: {id, declaration: `Example.${id}`},
  children: [{kind: 'text', tex}]});
const declaration = (id, tex, fragments) => ({id, occurrenceKey: `document/${id}`,
  name: id, title: id, kind: 'theorem', doc: '', hasSorry: false, signature: null,
  htmlMacros: {}, contextRows: [], displayBody: {kind: 'formula', expr: {tex, fragments}}});
const equal = declaration('Example.equal', 'x=x', [{kind: 'reference',
  target: {id: '1', declaration: 'Eq'}, children: [ref('2', 'x'),
    {kind: 'text', tex: '='}, ref('2', 'x')]}]);
const applied = declaration('Example.applied', 'f(x)', [{kind: 'reference',
  target: {id: '3', declaration: 'Example.f'}, children: [
    {kind: 'text', tex: 'f('}, ref('2', 'x'), {kind: 'text', tex: ')'}]}]);
const plan = {schema: 3, contractVersion: 1, title: 'Nested references',
  assets: {htmlMacros: {}}, blocks: [equal, applied].map(value => ({kind: 'declaration', value})),
  declarations: [equal, applied]};

const browser = await chromium.launch({headless: true, args: ['--no-sandbox']});
try {
  const page = await browser.newPage({viewport: {width: 900, height: 700}});
  await page.setContent('<!doctype html><div id="panel">static fallback</div>');
  await page.addScriptTag({path: path.join(root, 'web/dist/leanprint-runtime.js')});
  const result = await page.evaluate(plan => {
    const events = [];
    window.LeanPrintRuntime.mountLeanPrint(document.getElementById('panel'), plan, {
      resolveLink: target => `/${target.id}`,
      onActivate: target => events.push(target.id),
    });
    const shadow = document.getElementById('panel').shadowRoot;
    const eq = shadow.querySelector('[data-declaration-id="Example.equal"]');
    const app = shadow.querySelector('[data-declaration-id="Example.applied"]');
    const operator = eq.querySelector('.katex .mrel');
    const children = [...eq.querySelectorAll('[data-lean-ref="2"]')];
    const close = app.querySelector('.katex .mclose');
    operator?.dispatchEvent(new MouseEvent('click', {bubbles: true, cancelable: true}));
    children[0]?.dispatchEvent(new MouseEvent('click', {bubbles: true, cancelable: true}));
    close?.dispatchEvent(new MouseEvent('click', {bubbles: true, cancelable: true}));
    return {errors: shadow.querySelectorAll('.katex-error').length,
      nestedAnchors: shadow.querySelectorAll('a a').length,
      equalText: eq.querySelector('[data-lean-ref="1"]')?.textContent,
      appText: app.querySelector('[data-lean-ref="3"]')?.textContent,
      operatorHref: operator?.closest('a')?.getAttribute('href') ?? null,
      childHrefs: children.map(node => node.closest('a')?.getAttribute('href') ?? null),
      closeHref: close?.closest('a')?.getAttribute('href') ?? null,
      events};
  }, plan);
  assert.equal(result.errors, 0);
  assert.equal(result.nestedAnchors, 0);
  assert.equal(result.equalText, 'x=x');
  assert.equal(result.appText, 'f(x)');
  assert.equal(result.operatorHref, '/1');
  assert.deepEqual(result.childHrefs, ['/2', '/2']);
  assert.equal(result.closeHref, '/3');
  assert.deepEqual(result.events, ['1', '2', '3']);
  console.log(JSON.stringify(result));
} finally {
  await browser.close();
}
