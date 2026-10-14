/** Measure the planned one-line quantifier chain in real Chromium.
 * Usage: PLAYWRIGHT_MODULE=... KATEX_MODULE=... KATEX_CSS=... node experiments/runtime/joined_scope_probe.mjs
 */
import assert from 'node:assert/strict';
import fs from 'node:fs';
import {createRequire} from 'node:module';
import {renderPlan} from '../../web/render.ts';

const require = createRequire(import.meta.url);
const {chromium} = require(process.env.PLAYWRIGHT_MODULE || 'playwright');
const katex = require(process.env.KATEX_MODULE || 'katex');
const css = fs.readFileSync(process.env.KATEX_CSS || require.resolve('katex/dist/katex.min.css'), 'utf8');
const formula = tex => ({kind: 'formula', expr: {tex}});
const inner = {kind: 'scope', label: 'For every', continuation: '', compactBody: true,
  joinNextScope: false, bindings: [{id: 'y', formula: {tex: 'y_0,y_1,y_2\\in Y'}}],
  body: formula('P(x_0,y_0)')};
const outer = {kind: 'scope', label: 'There exists', continuation: '', compactBody: true,
  joinNextScope: true, bindings: [{id: 'x', formula: {tex: 'x_0,x_1,x_2\\in X'}}], body: inner};
const declaration = {id: 'Joined', occurrenceKey: 'document/0/Joined', title: 'Joined',
  kind: 'theorem', htmlMacros: {}, displayBody: outer};
const plan = {schema: 3, contractVersion: 1, title: 'Joined scopes', assets: {htmlMacros: {}},
  blocks: [{kind: 'declaration', value: declaration}], declarations: [declaration]};
const {html} = renderPlan(plan, {css, renderMath: (tex, display, macros) => katex.renderToString(tex,
  {displayMode: display, macros, throwOnError: true})});

const browser = await chromium.launch({headless: true, args: ['--no-sandbox']});
try {
  const views = [];
  for (const width of [1200, 360]) {
    const page = await browser.newPage({viewport: {width, height: 600}});
    await page.setContent(html);
    const view = await page.evaluate(() => {
      const rows = [...document.querySelectorAll('.logic-binders')].map(node =>
        Math.round(node.getBoundingClientRect().top));
      const formula = Math.round(document.querySelector('.logic-scope .formula').getBoundingClientRect().top);
      return {rows, formula, viewport: innerWidth,
        scrollWidth: document.documentElement.scrollWidth,
        errors: document.querySelectorAll('.katex-error').length};
    });
    views.push(view);
    await page.close();
  }
  assert.equal(views[0].errors + views[1].errors, 0);
  assert.ok(views.every(view => view.scrollWidth <= view.viewport), JSON.stringify(views));
  assert.ok(Math.max(...views[0].rows, views[0].formula) - Math.min(...views[0].rows, views[0].formula) < 8,
    `wide quantifiers did not share a line: ${JSON.stringify(views[0])}`);
  assert.ok(views[1].rows[1] > views[1].rows[0] + 8,
    `narrow quantifiers did not wrap: ${JSON.stringify(views[1])}`);
  console.log(JSON.stringify(views));
} finally {
  await browser.close();
}
