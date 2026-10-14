/** Browser navigation on repeated references extracted from actual Lean source.
 * PLAYWRIGHT_MODULE=... node experiments/runtime/extracted_occurrence_probe.mjs [PLAN.json]
 */
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import {createRequire} from 'node:module';
import {declarationsOf} from '../../web/plan.ts';

const require = createRequire(import.meta.url);
const {chromium} = require(process.env.PLAYWRIGHT_MODULE || 'playwright');
const root = path.resolve(import.meta.dirname, '../..');
const planPath = path.resolve(process.argv[2]
  || path.join(root, 'output/acceptance/printer-integration-plan.json'));
const plan = JSON.parse(fs.readFileSync(planPath, 'utf8'));
const declaration = declarationsOf(plan).find(d => d.id === 'PrinterIntegration.repeated');
assert.ok(declaration, 'real source plan lacks PrinterIntegration.repeated');
const [outer] = declaration.displayBody?.body?.expr?.fragments ?? [];
const repeats = outer?.children?.filter(f => f.kind === 'reference') ?? [];
assert.equal(repeats.length, 2, 'real source plan lacks two repeated binder references');
assert.equal(repeats[0].target.id, repeats[1].target.id);
assert.equal(repeats[0].target.bindingId, repeats[1].target.bindingId);
assert.notEqual(repeats[0].target.occurrence, repeats[1].target.occurrence);
const occurrences = repeats.map(f => f.target.occurrence);
const semanticId = repeats[0].target.id;

const browser = await chromium.launch({headless: true, args: ['--no-sandbox']});
try {
  const page = await browser.newPage({viewport: {width: 1000, height: 700}});
  await page.setContent('<!doctype html><div id="first"></div><div id="second"></div><div id="default"></div>');
  await page.addScriptTag({path: path.join(root, 'web/dist/leanprint-runtime.js')});
  const result = await page.evaluate(({plan, semanticId}) => {
    const events = [];
    const links = {};
    for (const name of ['first', 'second', 'default']) {
      const host = document.getElementById(name);
      const bindings = name === 'default' ? {} : {
        resolveLink: target => `/${name}/${target.occurrence}`,
        onPreview: (target, context) => events.push({name, action: 'preview', target, context}),
        onActivate: (target, context) => events.push({name, action: 'activate', target, context}),
      };
      window.LeanPrintRuntime.mountLeanPrint(host, plan, bindings);
      const section = host.shadowRoot.querySelector('[data-declaration-id="PrinterIntegration.repeated"]');
      const formula = section.querySelector('.logic-body .formula');
      const markers = [...formula.querySelectorAll('[data-lean-ref]')]
        .filter(marker => marker.getAttribute('data-lean-ref') === semanticId);
      links[name] = markers.map(marker => ({
        ordinal: marker.getAttribute('data-lean-frag'),
        href: marker.closest('a')?.getAttribute('href') ?? null,
      }));
      if (name !== 'default') for (const marker of [...markers].reverse()) {
        marker.dispatchEvent(new PointerEvent('pointerover', {bubbles: true, composed: true}));
        marker.dispatchEvent(new MouseEvent('click', {bubbles: true, cancelable: true,
          composed: true}));
      }
    }
    return {links, events,
      errors: ['first', 'second', 'default'].reduce((count, name) => count
        + document.getElementById(name).shadowRoot.querySelectorAll('.katex-error').length, 0)};
  }, {plan, semanticId});
  assert.equal(result.errors, 0);
  for (const name of ['first', 'second']) assert.deepEqual(result.links[name], [
    {ordinal: '1', href: `/${name}/${occurrences[0]}`},
    {ordinal: '2', href: `/${name}/${occurrences[1]}`},
  ]);
  assert.deepEqual(result.links.default, [
    {ordinal: '1', href: null}, {ordinal: '2', href: null},
  ]);
  assert.deepEqual(result.events.map(e => [e.name, e.action, e.target.occurrence]), [
    ['first', 'preview', occurrences[1]], ['first', 'activate', occurrences[1]],
    ['first', 'preview', occurrences[0]], ['first', 'activate', occurrences[0]],
    ['second', 'preview', occurrences[1]], ['second', 'activate', occurrences[1]],
    ['second', 'preview', occurrences[0]], ['second', 'activate', occurrences[0]],
  ]);
  assert.ok(result.events.every(e => e.target.id === semanticId
    && e.target.bindingId === repeats[0].target.bindingId
    && e.context.declarationId === declaration.id
    && e.context.occurrenceKey === declaration.occurrenceKey));
  console.log(JSON.stringify({sourcePlan: path.relative(root, planPath),
    semanticId, occurrences, links: result.links,
    routedOccurrences: result.events.map(e => e.target.occurrence), errors: result.errors}));
} finally { await browser.close(); }
