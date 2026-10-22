// Browser smoke test for real KaTeX activation in generated Manual/Slides pages.
// Run with LD_LIBRARY_PATH pointing to the locally extracted browser libraries.
const fs = require('fs');
const path = require('path');
const {require: webRequire} = require('../browser/support.mjs');
const {chromium} = webRequire(process.env.PLAYWRIGHT_MODULE || 'playwright');

const root = path.resolve(__dirname, '../../output/native-hosts');
const pages = [
  ['manual', path.join(root, 'package-test/html-single/index.html'), 5],
  ['slides', path.join(root, 'slides-test/index.html'), 4],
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
        groupedBinding: Array.from(document.querySelectorAll('.leanprint-math .katex'))
          .some(el => el.textContent.includes('x,y')),
        groupedBindingPrefix: (() => {
          const math = Array.from(document.querySelectorAll('.leanprint-math'))
            .find(el => el.textContent.includes('x,y'));
          return math ? Array.from(math.parentElement.childNodes)
            .filter(node => node.nodeType === Node.TEXT_NODE)
            .map(node => node.textContent).join('').trim() : null;
        })(),
        visiblePlaceholder: document.body.innerText.includes('LeanCode'),
      }));
      if (actual.katex < expectedKaTeX ||
          actual.fallback.join(',') !== 'unknown_x,unknown_rhs,empty_formula,empty_lhs,empty_rhs' ||
          !actual.groupedBinding ||
          actual.groupedBindingPrefix !== '' ||
          actual.visiblePlaceholder) {
        throw new Error(`${name} math activation failed: ${JSON.stringify(actual)}`);
      }
      await page.screenshot({ path: path.join(root, `${name}-browser.png`), fullPage: true });
      console.log(name, JSON.stringify(actual));
      await page.close();
    }
    for (const [name, expectedFallback] of [
      ['blog-page', 'unknown_x,unknown_rhs,empty_formula,empty_lhs,empty_rhs'],
      ['blog-post', 'empty_formula,empty_lhs,empty_rhs'],
    ]) {
      const page = await browser.newPage();
      await page.setContent(fs.readFileSync(path.join(root, `${name}.html`), 'utf8'));
      const actual = await page.evaluate(() => {
        const math = Array.from(document.querySelectorAll('.leanprint-math'))
          .find(el => el.querySelector('code.math.inline')?.textContent === 'x,y \\in X');
        return {
          fallback: Array.from(document.querySelectorAll('.leanprint-fallback'))
            .map(el => el.textContent),
          groupedBinding: !!math,
          groupedBindingPrefix: math ? Array.from(math.parentElement.childNodes)
            .filter(node => node.nodeType === Node.TEXT_NODE)
            .map(node => node.textContent).join('').trim() : null,
          visiblePlaceholder: document.body.innerText.includes('LeanCode'),
        };
      });
      if (actual.fallback.join(',') !== expectedFallback || !actual.groupedBinding ||
          actual.groupedBindingPrefix !== '' || actual.visiblePlaceholder) {
        throw new Error(`${name} component output failed: ${JSON.stringify(actual)}`);
      }
      console.log(name, JSON.stringify(actual));
      await page.close();
    }
  } finally {
    await browser.close();
  }
})().catch(error => { console.error(error); process.exitCode = 1; });
