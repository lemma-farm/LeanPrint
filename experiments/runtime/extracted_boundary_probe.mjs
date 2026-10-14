/** Browser ownership probe on a real Lean-extracted printer integration plan.
 * PLAYWRIGHT_MODULE=... node experiments/runtime/extracted_boundary_probe.mjs [PLAN.json]
 */
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import {createRequire} from 'node:module';

const require = createRequire(import.meta.url);
const {chromium} = require(process.env.PLAYWRIGHT_MODULE || 'playwright');
const root = path.resolve(import.meta.dirname, '../..');
const plan = JSON.parse(fs.readFileSync(path.resolve(process.argv[2]
  || path.join(root, 'output/acceptance/printer-integration-without-pattern-plan.json')), 'utf8'));
const boundary = plan.declarations.find(value => value.id === 'PrinterIntegration.literalBoundary');
assert.ok(boundary, 'source-extracted literalBoundary declaration is absent');
const outer = boundary.displayBody.expr.fragments.find(fragment => fragment.kind === 'reference');
const group = outer?.children.find(fragment => fragment.kind === 'group');
const inner = group?.children.find(fragment => fragment.kind === 'reference');
assert.ok(outer?.target?.id && inner?.target?.id, 'compiler did not retain nested group/reference');
const browserPlan = process.env.FULL_PLAN === '1' ? plan : {...plan,
  blocks: [{kind: 'declaration', value: boundary}], declarations: [boundary]};

const browser = await chromium.launch({headless: true, args: ['--no-sandbox']});
try {
  const page = await browser.newPage({viewport: {width: 1200, height: 900}});
  await page.setContent('<!doctype html><div id="panel">static fallback</div>');
  await page.addScriptTag({path: path.join(root, 'web/dist/leanprint-runtime.js')});
  const result = await page.evaluate(({plan, outerId, innerId}) => {
    const events = [];
    window.LeanPrintRuntime.mountLeanPrint(document.getElementById('panel'), plan, {
      onPreview: (target, context) => events.push({target, context}),
    });
    const shadow = document.getElementById('panel').shadowRoot;
    const section = shadow.querySelector('[data-declaration-id="PrinterIntegration.literalBoundary"]');
    const left = section?.querySelector(`[data-lean-stop] [data-lean-ref="${CSS.escape(innerId)}"]`);
    const right = [...(section?.querySelectorAll(`[data-lean-ref="${CSS.escape(innerId)}"]`) ?? [])]
      .find(marker => !marker.closest('[data-lean-stop]'));
    const operator = section?.querySelector('.katex .mrel');
    for (const item of [left, right, operator])
      item?.dispatchEvent(new PointerEvent('pointerover', {bubbles: true, composed: true}));
    return {left: Boolean(left), right: Boolean(right), operator: Boolean(operator),
      errors: shadow.querySelectorAll('.katex-error').length,
      stops: section?.querySelectorAll('[data-lean-stop]').length ?? 0,
      events, outerId, innerId};
  }, {plan: browserPlan, outerId: outer.target.id, innerId: inner.target.id});
  assert.equal(result.errors, 0);
  assert.equal(result.left && result.right && result.operator, true);
  assert.ok(result.stops >= 1);
  assert.deepEqual(result.events.map(event => event.target.id),
    [inner.target.id, inner.target.id, outer.target.id]);
  assert.ok(result.events.every(event =>
    event.context.declarationId === 'PrinterIntegration.literalBoundary'));
  console.log(JSON.stringify({sourceExtracted: true, stops: result.stops,
    targetIds: result.events.map(event => event.target.id), errors: result.errors}));
} finally {
  await browser.close();
}
