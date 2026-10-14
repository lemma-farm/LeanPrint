/** Real KaTeX/Chromium probe for a non-navigable nested expression boundary.
 * PLAYWRIGHT_MODULE=... TYPESCRIPT_MODULE=... KATEX_MODULE=... node experiments/runtime/group_navigation_probe.mjs
 */
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import {createRequire} from 'node:module';
import {renderPlan} from '../../web/render.ts';

const require = createRequire(import.meta.url);
const {chromium} = require(process.env.PLAYWRIGHT_MODULE || 'playwright');
const ts = require(process.env.TYPESCRIPT_MODULE || 'typescript');
const katex = require(process.env.KATEX_MODULE || 'katex');
const css = fs.readFileSync(process.env.KATEX_CSS || require.resolve('katex/dist/katex.min.css'), 'utf8');
const fragments = [{kind: 'reference', target: {id: '102', declaration: 'Demo.f', bindingId: null}, children: [
  {kind: 'text', tex: 'f('},
  {kind: 'group', children: [{kind: 'text', tex: '1'}]},
  {kind: 'text', tex: ')+'},
  {kind: 'group', children: [{kind: 'reference',
    target: {id: '120', declaration: null, bindingId: 'binder/x'},
    children: [{kind: 'text', tex: 'x'}]}]},
]}];
const declaration = {id: 'Group', occurrenceKey: 'document/0/Group', title: 'Group',
  kind: 'theorem', htmlMacros: {}, displayBody: {kind: 'formula', expr: {tex: 'f(1)+x', fragments}}};
const plan = {schema: 3, contractVersion: 1, title: 'Grouped navigation',
  assets: {htmlMacros: {}}, blocks: [{kind: 'declaration', value: declaration}], declarations: [declaration]};
const {html} = renderPlan(plan, {css, interactiveReferences: true,
  renderMath: (tex, display, macros, ids, allowStop) => katex.renderToString(tex, {
    displayMode: display, throwOnError: true, strict: 'ignore', macros,
    trust: context => context.command === '\\htmlData'
      && Object.keys(context.attributes ?? {}).length === 1
      && (ids?.has(context.attributes?.['data-lean-ref']) === true
        || (allowStop === true && context.attributes?.['data-lean-stop'] === '1')),
  })});
const source = fs.readFileSync(path.resolve(import.meta.dirname, '../../web/navigation.ts'), 'utf8');
const compiled = ts.transpileModule(source, {compilerOptions: {
  target: ts.ScriptTarget.ES2020, module: ts.ModuleKind.CommonJS,
}}).outputText;

const browser = await chromium.launch({headless: true, args: ['--no-sandbox']});
try {
  const page = await browser.newPage({viewport: {width: 800, height: 600}});
  await page.setContent(html);
  await page.addScriptTag({content: `const module={exports:{}};const exports=module.exports;${compiled};window.attachNavigation=module.exports.attachNavigation;`});
  await page.evaluate(() => {
    window.navigationEvents = [];
    window.attachNavigation(document.querySelector('main'),
      (target, action) => window.navigationEvents.push({id: target.id, bindingId: target.bindingId, action}));
  });
  assert.equal(await page.locator('[data-lean-ref="102"]').count(), 1);
  assert.equal(await page.locator('[data-lean-ref="120"]').count(), 1);
  assert.equal(await page.locator('[data-lean-stop]').count(), 2);
  await page.locator('[data-lean-ref="102"]').hover();
  await page.locator('[data-lean-stop]').first().hover();
  await page.locator('[data-lean-ref="120"]').hover();
  const events = await page.evaluate(() => window.navigationEvents);
  assert.deepEqual(events.map(event => event.id), ['102', '120']);
  assert.equal(events[1].bindingId, 'binder/x');
  console.log(JSON.stringify({references: 2, stoppedGroups: 2, events}));
  await page.close();
} finally {
  await browser.close();
}
