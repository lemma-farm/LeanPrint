// Validate actual Verso output using an existing Playwright installation.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const {pathToFileURL} = require('node:url');
const {chromium} = require(process.env.LEANPRINT_PLAYWRIGHT || 'playwright');

(async () => {
  const [input, output] = process.argv.slice(2);
  const data = JSON.parse(fs.readFileSync(input, 'utf8'));
  const browser = await chromium.launch({headless: true, args: ['--no-sandbox']});
  try {
    const page = await browser.newPage({viewport: {width: 1400, height: 1000}});
    const errors = [];
    page.on('pageerror', error => errors.push(error.message));
    page.on('dialog', dialog => { errors.push('Unexpected script execution'); dialog.dismiss(); });
    await page.goto(pathToFileURL(path.resolve(output, 'html-single/index.html')).href);
    await page.evaluate(() => document.fonts.ready);
    assert.deepEqual(errors, []);
    const math = await page.locator('.math').count();
    assert.equal(await page.locator('.math .katex').count(), math);
    assert.deepEqual(await page.locator('.katex-error, .katex [style*="color"]').allTextContents(), []);
    const code = await page.locator('pre').allTextContents();
    for (const d of data.declarations) {
      assert(code.includes(d.source), `Missing or changed source: ${d.name} at ${d.line}`);
      if (d.leanType) assert(code.includes(d.leanType), `Missing signature: ${d.name}`);
    }
    assert.equal(await page.evaluate(() => document.documentElement.scrollWidth > innerWidth), false);

    // Representative screenshots use the first annotated notation with operands
    // and the first theorem; no particular theorem name is built into the test.
    for (const [label, entry] of [
      ['notation', data.declarations.find(d => d.kind === 'notation' && /#1/.test(d.source) && /:arg/.test(d.source))],
      ['theorem', data.declarations.find(d => d.kind === 'theorem')],
    ]) {
      if (!entry) continue;
      await page.locator(`#source-${entry.line}`).evaluate(el => {
        window.scrollTo(0, el.getBoundingClientRect().top + window.scrollY - 90);
      });
      await page.screenshot({path: path.resolve(output, `${label}-preview.png`)});
    }
    console.log(JSON.stringify({sourceEntries: data.declarations.length, mathPreviews: math,
      browserErrors: errors, literalSourcesUnchanged: true}));
  } finally {
    await browser.close();
  }
})().catch(error => { console.error(error); process.exitCode = 1; });
