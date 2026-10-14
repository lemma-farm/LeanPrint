/** Test two independent browser mounts of a fresh source-extracted plan.
 * PLAYWRIGHT_MODULE=... node experiments/runtime/host_mount_probe.mjs [PLAN.json]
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
  || path.join(root, 'output/acceptance/heldout-plan.json')), 'utf8'));
const declarations = declarationsOf(plan);
const first = declarations.find(value => value.id === 'HeldOut.sum_comm');
assert.ok(first, 'fresh held-out plan lacks the selected repeated lemma');
const binder = first.displayBody.bindings[0].formula.fragments.find(f => f.kind === 'reference');
assert.ok(binder?.target?.bindingId, 'fresh held-out plan lacks an extracted binder target');
const id = binder.target.id;
const bindingId = binder.target.bindingId;

const browser = await chromium.launch({headless: true, args: ['--no-sandbox']});
try {
  const page = await browser.newPage({viewport: {width: 1200, height: 900}});
  await page.setContent('<!doctype html><html><body><div id="one">native fallback one</div><div id="two">native fallback two</div><div id="default">native fallback default</div></body></html>');
  await page.addScriptTag({path: path.join(root, 'web/dist/leanprint-runtime.js')});
  const setup = await page.evaluate(({plan, bindingId}) => {
    window.events = [];
    for (const name of ['one', 'two', 'default']) {
      const bindings = name === 'default' ? {} : {
        resolveLink: (target, context) => target.bindingId === bindingId
          ? `/${name}#binder` : null,
        onActivate: (target, context) => window.events.push({instance: name,
          action: 'activate', target, context}),
        onPreview: (target, context) => window.events.push({instance: name,
          action: 'preview', target, context}),
      };
      window.LeanPrintRuntime.mountLeanPrint(document.getElementById(name), plan, bindings);
    }
    return ['one', 'two', 'default'].map(name => {
      const root = document.getElementById(name).shadowRoot;
      return {name, declarations: root.querySelectorAll('.leanprint-declaration').length,
        documentTitles: root.querySelectorAll('main.leanprint-document > h1').length,
        styleSheets: root.adoptedStyleSheets.length,
        keyboardRefs: root.querySelectorAll('[data-lean-ref][tabindex="0"]').length,
        refs: root.querySelectorAll('[data-lean-ref]').length,
        errors: root.querySelectorAll('.katex-error').length};
    });
  }, {plan, bindingId});
  for (const item of setup) {
    assert.equal(item.declarations, declarations.length);
    assert.equal(item.documentTitles, 0);
    assert.equal(item.styleSheets, 1);
    assert.ok(item.refs > 0);
    if (item.name === 'default') assert.equal(item.keyboardRefs, 0);
    else assert.ok(item.keyboardRefs > 0);
    assert.equal(item.errors, 0);
  }
  const result = await page.evaluate(({id}) => {
    const marker = name => document.getElementById(name).shadowRoot
      .querySelector(`[data-lean-ref="${CSS.escape(id)}"]`);
    const links = Object.fromEntries(['one', 'two', 'default'].map(name =>
      [name, marker(name)?.closest('a')?.getAttribute('href') ?? null]));
    for (const name of ['one', 'two', 'default']) {
      marker(name)?.dispatchEvent(new PointerEvent('pointerover', {bubbles: true, composed: true}));
      marker(name)?.dispatchEvent(new MouseEvent('click', {bubbles: true, cancelable: true, composed: true}));
    }
    return {links, events: window.events, location: location.href};
  }, {id});
  assert.deepEqual(result.links, {one: '/one#binder', two: '/two#binder', default: null});
  assert.deepEqual(result.events.map(event => [event.instance, event.action]),
    [['one', 'preview'], ['one', 'activate'], ['two', 'preview'], ['two', 'activate']]);
  assert.ok(result.events.every(event => event.target.bindingId === bindingId));
  assert.notEqual(result.events[0].context.occurrenceKey, null);
  const keyboardTarget = await page.evaluate(({id}) => {
    window.events.length = 0;
    const root = document.getElementById('one').shadowRoot;
    const button = root.querySelector('[data-lean-ref][role="button"][tabindex="0"]');
    const linkMarker = root.querySelector(`[data-lean-ref="${CSS.escape(id)}"]`);
    if (!button || !linkMarker?.closest('a')) return null;
    linkMarker.dispatchEvent(new KeyboardEvent('keydown', {key: 'Enter', bubbles: true,
      cancelable: true, composed: true}));
    button.focus();
    return button.getAttribute('data-lean-ref');
  }, {id});
  assert.ok(keyboardTarget, 'callback-only reference must be keyboard focusable');
  await page.keyboard.press('Enter');
  await page.keyboard.press('Space');
  const keyboardEvents = await page.evaluate(() => window.events.map(event =>
    [event.action, event.target.id]));
  assert.deepEqual(keyboardEvents, [
    ['preview', keyboardTarget], ['activate', keyboardTarget], ['activate', keyboardTarget],
  ]);
  const lifecycle = await page.evaluate(({plan}) => {
    const container = document.getElementById('default');
    const old = window.LeanPrintRuntime.mountLeanPrint(container, plan, {onActivate() {}});
    const oldButton = old.root.querySelector('[role="button"][tabindex="0"]');
    const current = window.LeanPrintRuntime.mountLeanPrint(container, plan, {onActivate() {}});
    old.dispose();
    const remained = container.shadowRoot.querySelectorAll('.leanprint-declaration').length;
    const currentButton = current.root.querySelector('[role="button"][tabindex="0"]');
    current.dispose();
    return {remained, restored: container.shadowRoot.querySelector('slot') !== null,
      oldRestored: oldButton?.getAttribute('role') === null
        && oldButton?.getAttribute('tabindex') === null,
      currentRestored: currentButton?.getAttribute('role') === null
        && currentButton?.getAttribute('tabindex') === null,
      sharedStyle: document.getElementById('one').shadowRoot.adoptedStyleSheets[0]
        === document.getElementById('two').shadowRoot.adoptedStyleSheets[0]};
  }, {plan});
  assert.equal(lifecycle.remained, declarations.length);
  assert.equal(lifecycle.restored, true);
  assert.equal(lifecycle.oldRestored, true);
  assert.equal(lifecycle.currentRestored, true);
  assert.equal(lifecycle.sharedStyle, true);
  console.log(JSON.stringify({targetId: id, bindingId, links: result.links,
    callbacks: result.events.length, instances: setup.length, extracted: true,
    sharedStyle: lifecycle.sharedStyle, staleDisposeSafe: true,
    keyboardActivations: keyboardEvents.filter(event => event[0] === 'activate').length}));
  await page.close();
} finally {
  await browser.close();
}
