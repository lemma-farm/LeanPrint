/** Verify that wide mathematics is reachable by keyboard in final static HTML.
 * PLAYWRIGHT_MODULE=... LD_LIBRARY_PATH=... node experiments/runtime/scroll_access_probe.mjs
 */
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import {createHash} from 'node:crypto';
import {createRequire} from 'node:module';
import {pathToFileURL} from 'node:url';

const require = createRequire(import.meta.url);
const {chromium} = require(process.env.PLAYWRIGHT_MODULE || 'playwright');
const root = path.resolve(import.meta.dirname, '../..');
const reportPath = path.join(root, 'output/acceptance/browser/scroll-access.json');
const cases = [
  ['coarse-de-giorgi', '.logic-binders'],
  ['coarse-de-giorgi', '.equation-parts .math-with-fragments'],
  ['navier-stokes', '.logic-body'],
];
async function sha256(file) {
  const hash = createHash('sha256');
  for await (const chunk of fs.createReadStream(file)) hash.update(chunk);
  return hash.digest('hex');
}

const report = {schema: 1, status: 'running', generatedAtUtc: new Date().toISOString(),
  scope: 'Existing final static HTML at 360px; focused native scroll containers receive ArrowRight in Chromium',
  cases: []};
function save() {
  fs.mkdirSync(path.dirname(reportPath), {recursive: true});
  fs.writeFileSync(reportPath, JSON.stringify(report, null, 2) + '\n');
}
save();
let browser;
try {
  browser = await chromium.launch({headless: true, args: ['--no-sandbox']});
  for (const [target, selector] of cases) {
    const htmlPath = path.join(root, 'output/targets', target, 'document.html');
    const page = await browser.newPage({viewport: {width: 360, height: 900}});
    page.setDefaultTimeout(600_000);
    try {
      await page.goto(pathToFileURL(htmlPath).href, {waitUntil: 'load'});
      const initial = await page.evaluate(selector => {
        const element = [...document.querySelectorAll(selector)]
          .find(node => node.scrollWidth - node.clientWidth > 30);
        if (!element) throw new Error(`No scrollable ${selector} found`);
        element.scrollIntoView();
        element.scrollLeft = 0;
        element.focus();
        window.scrollTarget = element;
        return {active: document.activeElement === element,
          maxScroll: element.scrollWidth - element.clientWidth,
          documentWidth: document.documentElement.scrollWidth};
      }, selector);
      await page.keyboard.press('ArrowRight');
      await page.waitForTimeout(180);
      const after = await page.evaluate(() => ({active: document.activeElement === window.scrollTarget,
        scrollLeft: window.scrollTarget.scrollLeft}));
      assert.equal(initial.documentWidth, 360);
      assert.equal(initial.active && after.active, true);
      assert.ok(after.scrollLeft > 0 && after.scrollLeft <= initial.maxScroll);
      report.cases.push({target, selector, htmlSha256: await sha256(htmlPath),
        maxScroll: initial.maxScroll, keyboardScroll: after.scrollLeft,
        focused: after.active, status: 'pass'});
      save();
    } finally { await page.close(); }
  }
  report.status = 'pass';
  save();
  console.log(JSON.stringify({report: reportPath, cases: report.cases}));
} catch (error) {
  report.status = 'fail';
  report.error = String(error);
  save();
  throw error;
} finally { await browser?.close(); }
