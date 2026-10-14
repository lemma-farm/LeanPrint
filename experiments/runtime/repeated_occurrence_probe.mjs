/** Same semantic ID, distinct typed occurrences, two independent hosts.
 * PLAYWRIGHT_MODULE=... node experiments/runtime/repeated_occurrence_probe.mjs
 */
import assert from 'node:assert/strict';
import path from 'node:path';
import {createRequire} from 'node:module';

const require = createRequire(import.meta.url);
const {chromium} = require(process.env.PLAYWRIGHT_MODULE || 'playwright');
const root = path.resolve(import.meta.dirname, '../..');
const ref = occurrence => ({kind: 'reference',
  target: {id: '42', declaration: 'Example.same', occurrence},
  children: [{kind: 'text', tex: 'x'}]});
const declaration = {id: 'Example.lemma', occurrenceKey: 'document/0/Example.lemma',
  name: 'Example.lemma', title: 'Same', kind: 'theorem', doc: '', hasSorry: false,
  htmlMacros: {}, signature: null, contextRows: [], displayBody: {kind: 'formula',
    expr: {tex: 'x+x', fragments: [ref(1), {kind: 'text', tex: '+'}, ref(2)]}}};
const plan = {schema: 3, contractVersion: 2, title: 'Repeated occurrence',
  assets: {htmlMacros: {}}, blocks: [{kind: 'declaration', value: declaration}]};

const browser = await chromium.launch({headless: true, args: ['--no-sandbox']});
try {
  const page = await browser.newPage({viewport: {width: 900, height: 500}});
  await page.setContent('<!doctype html><div id="one"></div><div id="two"></div><div id="default"></div>');
  await page.addScriptTag({path: path.join(root, 'web/dist/leanprint-runtime.js')});
  const result = await page.evaluate(plan => {
    window.events = [];
    for (const name of ['one', 'two', 'default']) {
      const bindings = name === 'default' ? {} : {
        resolveLink: (target, context) => `/${name}/${target.occurrence}`,
        onPreview: (target, context) => window.events.push({name, action: 'preview', target, context}),
        onActivate: (target, context) => window.events.push({name, action: 'activate', target, context}),
      };
      window.LeanPrintRuntime.mountLeanPrint(document.getElementById(name), plan, bindings);
    }
    const links = {};
    for (const name of ['one', 'two', 'default']) {
      const markers = [...document.getElementById(name).shadowRoot.querySelectorAll('[data-lean-ref="42"]')];
      links[name] = markers.map(marker => ({fragment: marker.getAttribute('data-lean-frag'),
        href: marker.closest('a')?.getAttribute('href') ?? null}));
      if (name !== 'default') {
        for (const marker of [markers[1], markers[0]]) {
          marker.dispatchEvent(new PointerEvent('pointerover', {bubbles: true, composed: true}));
          marker.dispatchEvent(new MouseEvent('click', {bubbles: true, cancelable: true,
            composed: true}));
        }
      }
    }
    return {links, events: window.events, errors: [...document.querySelectorAll('div[id]')]
      .map(node => node.shadowRoot?.querySelectorAll('.katex-error').length ?? 0)
      .reduce((a, b) => a + b, 0)};
  }, plan);
  assert.deepEqual(result.links, {
    one: [{fragment: '0', href: '/one/1'}, {fragment: '1', href: '/one/2'}],
    two: [{fragment: '0', href: '/two/1'}, {fragment: '1', href: '/two/2'}],
    default: [{fragment: '0', href: null}, {fragment: '1', href: null}],
  });
  assert.deepEqual(result.events.map(event => [event.name, event.action,
    event.target.id, event.target.occurrence]), [
    ['one', 'preview', '42', 2], ['one', 'activate', '42', 2],
    ['one', 'preview', '42', 1], ['one', 'activate', '42', 1],
    ['two', 'preview', '42', 2], ['two', 'activate', '42', 2],
    ['two', 'preview', '42', 1], ['two', 'activate', '42', 1],
  ]);
  assert.ok(result.events.every(event => event.context.declarationId === 'Example.lemma'
    && event.context.occurrenceKey === 'document/0/Example.lemma'));
  assert.equal(result.errors, 0);
  console.log(JSON.stringify({sameId: '42', links: result.links,
    routedOccurrences: result.events.map(event => event.target.occurrence),
    errors: result.errors}));
} finally { await browser.close(); }
