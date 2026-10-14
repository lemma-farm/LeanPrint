/** Browser ownership probe on a real Lean-extracted printer integration plan.
 * PLAYWRIGHT_MODULE=... node experiments/runtime/extracted_boundary_probe.mjs [PLAN.json]
 */
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import {createRequire} from 'node:module';
import {declarationsOf} from '../../web/plan.ts';

const require = createRequire(import.meta.url);
const {chromium} = require(process.env.PLAYWRIGHT_MODULE || 'playwright');
const root = path.resolve(import.meta.dirname, '../..');
const plan = JSON.parse(fs.readFileSync(path.resolve(process.argv[2]
  || path.join(root, 'output/acceptance/printer-integration-plan.json')), 'utf8'));
const declarations = declarationsOf(plan);
const boundary = declarations.find(value => value.id === 'PrinterIntegration.literalBoundary');
assert.ok(boundary, 'source-extracted literalBoundary declaration is absent');
const outer = boundary.displayBody.expr.fragments.find(fragment => fragment.kind === 'reference');
const group = outer?.children.find(fragment => fragment.kind === 'group');
const inner = group?.children.find(fragment => fragment.kind === 'reference');
assert.ok(outer?.target?.id && inner?.target?.id, 'compiler did not retain nested group/reference');
const constants = declarations.find(value => value.id === 'PrinterIntegration.constants');
const constantRefs = constants?.displayBody?.expr?.fragments?.[0]?.children
  ?.filter(fragment => fragment.kind === 'reference') ?? [];
assert.equal(constantRefs.length, 2, 'source extraction lacks same-looking constants');
assert.notEqual(constantRefs[0].target.id, constantRefs[1].target.id);
const shadowed = declarations.find(value => value.id === 'PrinterIntegration.shadowed');
const shadowedBinders = new Map();
const collectBinders = node => {
  if (Array.isArray(node)) { for (const item of node) collectBinders(item); return; }
  if (!node || typeof node !== 'object') return;
  if (node.kind === 'reference' && node.target?.bindingId)
    shadowedBinders.set(node.target.bindingId, node.target.id);
  for (const [key, value] of Object.entries(node))
    if (!['evidence', 'logicalEvidence', 'originalBinding'].includes(key)) collectBinders(value);
};
collectBinders(shadowed?.displayBody);
assert.equal(shadowedBinders.size, 2, 'source extraction lacks shadowed local binders');
const browserPlan = process.env.FULL_PLAN === '1' || plan.contractVersion === 2 ? plan : {...plan,
  blocks: [{kind: 'declaration', value: boundary}], declarations: [boundary]};

const browser = await chromium.launch({headless: true, args: ['--no-sandbox']});
try {
  const page = await browser.newPage({viewport: {width: 1200, height: 900}});
  await page.setContent('<!doctype html><div id="panel">static fallback</div>');
  await page.addScriptTag({path: path.join(root, 'web/dist/leanprint-runtime.js')});
  const result = await page.evaluate(({plan, outerId, innerId, constantIds, binderIds}) => {
    const events = [];
    const activations = [];
    window.LeanPrintRuntime.mountLeanPrint(document.getElementById('panel'), plan, {
      onPreview: (target, context) => events.push({target, context}),
      onActivate: (target, context) => activations.push({target, context}),
    });
    const shadow = document.getElementById('panel').shadowRoot;
    const section = shadow.querySelector('[data-declaration-id="PrinterIntegration.literalBoundary"]');
    const left = section?.querySelector(`[data-lean-stop] [data-lean-ref="${CSS.escape(innerId)}"]`);
    const right = [...(section?.querySelectorAll(`[data-lean-ref="${CSS.escape(innerId)}"]`) ?? [])]
      .find(marker => !marker.closest('[data-lean-stop]'));
    const operator = section?.querySelector('.katex .mrel');
    const grouped = shadow.querySelector('[data-declaration-id="PrinterIntegration.groupedFallback"]');
    const constantSection = shadow.querySelector('[data-declaration-id="PrinterIntegration.constants"]');
    if (constantSection) for (const id of constantIds)
      constantSection.querySelector(`[data-lean-ref="${CSS.escape(id)}"]`)
        ?.dispatchEvent(new MouseEvent('click', {bubbles: true, cancelable: true}));
    const shadowedSection = shadow.querySelector('[data-declaration-id="PrinterIntegration.shadowed"]');
    if (shadowedSection) for (const id of binderIds)
      shadowedSection.querySelector(`[data-lean-ref="${CSS.escape(id)}"]`)
        ?.dispatchEvent(new MouseEvent('click', {bubbles: true, cancelable: true}));
    for (const item of [left, right, operator])
      item?.dispatchEvent(new PointerEvent('pointerover', {bubbles: true, composed: true}));
    return {left: Boolean(left), right: Boolean(right), operator: Boolean(operator),
      errors: shadow.querySelectorAll('.katex-error').length,
      stops: section?.querySelectorAll('[data-lean-stop]').length ?? 0,
      groupedFallback: grouped ? {
        mathExpressions: grouped.querySelectorAll('.katex').length,
        stops: grouped.querySelectorAll('[data-lean-stop]').length,
        text: grouped.textContent ?? '',
      } : null,
      events, activations, outerId, innerId};
  }, {plan: browserPlan, outerId: outer.target.id, innerId: inner.target.id,
    constantIds: constantRefs.map(fragment => fragment.target.id),
    binderIds: [...shadowedBinders.values()]});
  assert.equal(result.errors, 0);
  assert.equal(result.left && result.right && result.operator, true);
  assert.ok(result.stops >= 1);
  if (process.env.FULL_PLAN === '1') {
    assert.ok(result.groupedFallback, 'full plan omitted grouped fallback declaration');
    assert.equal(result.groupedFallback.mathExpressions, 1);
    assert.ok(result.groupedFallback.stops >= 3);
    assert.ok(result.groupedFallback.text.includes('foreignFunction'));
    assert.deepEqual(result.activations.map(event => event.target.declaration),
      ['PrinterIntegration.leftX', 'PrinterIntegration.rightX', null, null]);
    assert.deepEqual(result.activations.slice(2).map(event => event.target.bindingId),
      [...shadowedBinders.keys()]);
  }
  assert.deepEqual(result.events.map(event => event.target.id),
    [inner.target.id, inner.target.id, outer.target.id]);
  assert.ok(result.events.every(event =>
    event.context.declarationId === 'PrinterIntegration.literalBoundary'));
  console.log(JSON.stringify({sourceExtracted: true, stops: result.stops,
    targetIds: result.events.map(event => event.target.id), errors: result.errors,
    groupedFallback: result.groupedFallback?.stops ?? null,
    sameGlyphTargets: result.activations.slice(0, 2).map(event => event.target.declaration),
    shadowedBinders: result.activations.slice(2).map(event => event.target.bindingId)}));
} finally {
  await browser.close();
}
