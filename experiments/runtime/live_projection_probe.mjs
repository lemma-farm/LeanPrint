/** Mount the accepted unsaved-buffer result from the real live compiler test.
 * PLAYWRIGHT_MODULE=... node experiments/runtime/live_projection_probe.mjs
 */
import assert from 'node:assert/strict';
import crypto from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import {createRequire} from 'node:module';
import {declarationsOf} from '../../web/plan.ts';

const require = createRequire(import.meta.url);
const {chromium} = require(process.env.PLAYWRIGHT_MODULE || 'playwright');
const root = path.resolve(import.meta.dirname, '../..');
const plan = JSON.parse(fs.readFileSync(path.join(root, 'output/acceptance/live-plan.json'), 'utf8'));
const snapshot = JSON.parse(fs.readFileSync(path.join(root, 'output/acceptance/live-snapshot.json'), 'utf8'));
const sourceHash = crypto.createHash('sha256').update(snapshot.sourceText).digest('hex');
assert.equal(sourceHash, snapshot.sourceHash);
assert.equal(snapshot.profile, 'mathematics-pretty-v1');
assert.equal(declarationsOf(plan)[0]?.displayBody?.body?.expr?.tex, 'u + 0 = u');

const browser = await chromium.launch({headless: true, args: ['--no-sandbox']});
try {
  const page = await browser.newPage({viewport: {width: 1000, height: 650}});
  await page.setContent('<!doctype html><div id="panel">static fallback</div>');
  await page.addScriptTag({path: path.join(root, 'web/dist/leanprint-runtime.js')});
  const result = await page.evaluate(plan => {
    const events = [];
    window.LeanPrintRuntime.mountLeanPrint(document.getElementById('panel'), plan, {
      resolveLink: target => `/target/${target.id}`,
      onActivate: (target, context) => events.push({target, context}),
    });
    const shadow = document.getElementById('panel').shadowRoot;
    const formula = shadow.querySelector('.logic-body .formula');
    const binder = formula?.querySelector('[data-lean-ref][data-math-fragments]')
      || [...(formula?.querySelectorAll('[data-lean-ref]') ?? [])]
        .find(node => node.textContent?.trim() === 'u');
    binder?.dispatchEvent(new MouseEvent('click', {bubbles: true, cancelable: true}));
    return {declarations: shadow.querySelectorAll('.leanprint-declaration').length,
      katexErrors: shadow.querySelectorAll('.katex-error').length,
      nestedAnchors: shadow.querySelectorAll('a a').length,
      formulaText: formula?.querySelector('.katex-html')?.textContent?.trim() ?? null,
      binderHref: binder?.closest('a')?.getAttribute('href') ?? null,
      events};
  }, plan);
  assert.equal(result.declarations, 1);
  assert.equal(result.katexErrors, 0);
  assert.equal(result.nestedAnchors, 0);
  assert.ok(result.formulaText?.includes('u+0=u'));
  assert.ok(result.binderHref?.startsWith('/target/'));
  assert.equal(result.events.length, 1);
  assert.equal(result.events[0].target.bindingId, '_uniq.107');
  assert.equal(result.events[0].context.declarationId, 'livePreview');
  console.log(JSON.stringify({sourceHash, dependencyFingerprint: snapshot.dependencyFingerprint,
    version: snapshot.version, formulaText: result.formulaText,
    binderId: result.events[0].target.bindingId, errors: result.katexErrors,
    nestedAnchors: result.nestedAnchors}));
} finally { await browser.close(); }
