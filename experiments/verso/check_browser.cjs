// Browser smoke test for real KaTeX activation in generated Manual/Slides pages.
// Run with LD_LIBRARY_PATH pointing to the locally extracted browser libraries.
const { chromium } = require(
  '/home/jaume/Projects/Research/ChatGPT/LiveVerso/node_modules/playwright'
);
const path = require('path');

const root = '/home/jaume/Projects/LeanPrint/experiments/verso/output';
const pages = [
  ['manual', path.join(root, 'package-test/html-single/index.html'), 3],
  ['slides', path.join(root, 'slides-test/index.html'), 2],
];

(async () => {
  const browser = await chromium.launch({ headless: true, args: ['--no-sandbox'] });
  try {
    for (const [name, file, expectedKaTeX] of pages) {
      const page = await browser.newPage({ viewport: { width: 1280, height: 800 } });
      await page.goto('file://' + file, { waitUntil: 'load' });
      await page.waitForFunction(
        count => document.querySelectorAll('.leanprint-math .katex').length >= count,
        expectedKaTeX,
      );
      const actual = await page.evaluate(() => ({
        katex: document.querySelectorAll('.leanprint-math .katex').length,
        fallback: Array.from(document.querySelectorAll('.leanprint-fallback'))
          .map(el => el.textContent),
        visiblePlaceholder: document.body.innerText.includes('LeanCode'),
      }));
      if (actual.katex < expectedKaTeX ||
          actual.fallback.join(',') !== 'unknown_x,unknown_rhs' ||
          actual.visiblePlaceholder) {
        throw new Error(`${name} math activation failed: ${JSON.stringify(actual)}`);
      }
      await page.screenshot({ path: path.join(root, `${name}-browser.png`), fullPage: true });
      console.log(name, JSON.stringify(actual));
      await page.close();
    }
  } finally {
    await browser.close();
  }
})().catch(error => { console.error(error); process.exitCode = 1; });
