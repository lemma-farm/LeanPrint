/** Standalone KaTeX HTML keeps ordinary typed-target links without page JS.
 * KATEX_MODULE=... PLAYWRIGHT_MODULE=... node experiments/runtime/static_link_probe.mjs
 */
import assert from 'node:assert/strict';
import {createRequire} from 'node:module';
import {renderPlan} from '../../web/render.ts';
import {katexRenderer} from '../../web/katex.ts';

const require = createRequire(import.meta.url);
const {chromium} = require(process.env.PLAYWRIGHT_MODULE || 'playwright');
if (!process.env.KATEX_MODULE) throw new Error('Set KATEX_MODULE to an installed KaTeX JS file');
const katex = require(process.env.KATEX_MODULE);
const ref = (id, tex, occurrence = null) => ({kind: 'reference',
  target: {id, declaration: `Example.${id}`, occurrence},
  children: [{kind: 'text', tex}]});
const d = {id: 'Example.equal', occurrenceKey: 'document/0/Example.equal',
  name: 'Example.equal', title: 'Equal', kind: 'theorem', doc: '', hasSorry: false,
  htmlMacros: {}, signature: null, contextRows: [], displayBody: {kind: 'formula',
    expr: {tex: 'x=x', fragments: [{kind: 'reference', target: {id: '1', declaration: 'Eq'},
      children: [ref('2', 'x', 1), {kind: 'text', tex: '='}, ref('2', 'x', 2)]}]}}};
const plan = {schema: 3, contractVersion: 1, title: 'Static links', assets: {htmlMacros: {}},
  blocks: [{kind: 'declaration', value: d}], declarations: [d]};
const {html} = renderPlan(plan, {renderMath: katexRenderer(katex),
  resolveLink: target => `https://example.test/${target.id}/${target.occurrence ?? 0}`});

const browser = await chromium.launch({headless: true, args: ['--no-sandbox']});
try {
  const context = await browser.newContext({javaScriptEnabled: false});
  const page = await context.newPage();
  await page.route('https://example.test/**', route => route.fulfill({status: 200,
    contentType: 'text/html', body: '<h1>Native link reached</h1>'}));
  await page.setContent(html);
  const links = await page.evaluate(() => {
    const operator = document.querySelector('.katex .mrel');
    const children = [...document.querySelectorAll('[data-lean-ref="2"]')];
    return {errors: document.querySelectorAll('.katex-error').length,
      nestedAnchors: document.querySelectorAll('a a').length,
      operator: operator?.closest('a')?.getAttribute('href') ?? null,
      children: children.map(node => node.closest('a')?.getAttribute('href') ?? null)};
  });
  assert.deepEqual(links, {errors: 0, nestedAnchors: 0,
    operator: 'https://example.test/1/0',
    children: ['https://example.test/2/1', 'https://example.test/2/2']});
  await Promise.all([page.waitForURL('https://example.test/2/2'),
    page.locator('[data-lean-ref="2"]').last().click()]);
  assert.equal(await page.locator('h1').textContent(), 'Native link reached');
  console.log(JSON.stringify({javaScriptEnabled: false, links, nativeNavigation: page.url()}));
  await context.close();
} finally { await browser.close(); }
