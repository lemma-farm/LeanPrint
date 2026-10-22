// Exercise two independent host-owned navigation bindings on native Manual output.
const path = require('path');
const {require: webRequire} = require('../browser/support.mjs');
const {chromium} = webRequire(process.env.PLAYWRIGHT_MODULE || 'playwright');

const output = path.resolve(__dirname, '../../output/native-hosts');
const html = 'file://' + path.join(output, 'interactive-test/html-single/index.html');

(async () => {
  const browser = await chromium.launch({ headless: true, args: ['--no-sandbox'] });
  try {
    const page = await browser.newPage({ viewport: { width: 1280, height: 800 } });
    await page.goto(html, { waitUntil: 'load' });
    const initial = await page.evaluate(() => {
      window.leanPrintEvents = [];
      return Array.from(document.querySelectorAll('.leanprint-interactive')).map(root => {
        const instance = root.getAttribute('data-leanprint-instance');
        const plan = JSON.parse(root.querySelector('.leanprint-plan').textContent);
        const canonical = JSON.stringify(plan);
        const bindings = {
          resolveLink: target => `#${instance}-${target.id}`,
          onActivate: (target, context) =>
            window.leanPrintEvents.push({ instance, action: 'activate', target, context }),
          onPreview: (target, context) =>
            window.leanPrintEvents.push({ instance, action: 'preview', target, context }),
        };
        window.LeanPrintRuntime.mountLeanPrint(root, plan, bindings);
        const marker = root.shadowRoot.querySelector('[data-lean-ref]');
        return {
          instance,
          href: marker?.closest('a')?.getAttribute('href'),
          hasContext: !!root.shadowRoot.querySelector('.declaration-context'),
          hasStatement: !!root.shadowRoot.querySelector('.formula'),
          staticFallback: !!root.querySelector('.leanprint-static'),
          unchanged: canonical === JSON.stringify(plan),
          selectionKnown: plan.coverage.selectionKnown,
          accountingComplete: plan.coverage.accountingComplete,
          rendered: plan.coverage.rendered.length,
          fallback: plan.coverage.fallback.length,
          fallbackDiagnostic: plan.diagnostics.entries.some(d =>
            d.code === 'presentation.fallback' &&
            d.occurrenceKey === plan.blocks[0].value.occurrenceKey),
        };
      });
    });
    if (initial.length !== 2 ||
        initial[0].href !== '#host-a-101' ||
        initial[1].href !== '#host-b-101' ||
        initial[0].rendered !== 1 || initial[0].fallback !== 0 ||
        initial[1].rendered !== 0 || initial[1].fallback !== 1 ||
        !initial[1].fallbackDiagnostic ||
        initial.some(item => !item.hasContext || !item.hasStatement || !item.staticFallback ||
          !item.unchanged || item.selectionKnown || item.accountingComplete)) {
      throw new Error('Independent native panels failed to mount: ' + JSON.stringify(initial));
    }
    const markers = page.locator('.leanprint-interactive [data-lean-ref]');
    await markers.nth(0).hover();
    await markers.nth(0).click();
    await markers.nth(1).hover();
    await markers.nth(1).click();
    const events = await page.evaluate(() => window.leanPrintEvents);
    const activations = events.filter(e => e.action === 'activate');
    if (activations.length !== 2 ||
        activations[0].instance !== 'host-a' ||
        activations[1].instance !== 'host-b' ||
        activations.some(e => e.target.id !== '101' ||
          e.context.declarationId !== 'Example.lemma' || !e.context.occurrenceKey)) {
      throw new Error('Host action isolation failed: ' + JSON.stringify(events));
    }
    await page.screenshot({
      path: path.join(output, 'interactive-browser.png'),
      fullPage: true,
    });
    console.log('Native Manual two-host mount/navigation passed', JSON.stringify({initial, events}));
  } finally {
    await browser.close();
  }
})().catch(error => { console.error(error); process.exitCode = 1; });
