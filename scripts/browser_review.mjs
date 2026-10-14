/** Generate reproducible narrow/wide browser evidence for every pinned target.
 *
 * Usage: node scripts/browser_review.mjs [output/targets] [output/acceptance/browser]
 * PLAYWRIGHT_MODULE can point to an already installed Playwright package.
 * The report is measurement evidence; a reviewer must inspect screenshots.
 */
import fs from 'node:fs';
import path from 'node:path';
import {createRequire} from 'node:module';
import {pathToFileURL} from 'node:url';
import {declarationsOf} from '../web/plan.ts';

const require = createRequire(import.meta.url);
let chromium;
try {
  ({chromium} = require(process.env.PLAYWRIGHT_MODULE || 'playwright'));
} catch {
  process.stderr.write('Playwright is unavailable. Set PLAYWRIGHT_MODULE to an installed Playwright package for browser review.\n');
  process.exit(2);
}

const ROOT = path.resolve(import.meta.dirname, '..');
const targetsRoot = path.resolve(process.argv[2] || path.join(ROOT, 'output/targets'));
const evidenceRoot = path.resolve(process.argv[3] || path.join(ROOT, 'output/acceptance/browser'));
const targets = ['ckn-expressions', 'ckn-reference', 'ckn-targets', 'heat-targets',
  'kdv-targets', 'coarse-de-giorgi', 'coarse-de-giorgi-mathlib', 'navier-stokes'];
fs.mkdirSync(evidenceRoot, {recursive: true});
const report = {schema: 1, generatedAtUtc: new Date().toISOString(),
  targetRoot: targetsRoot, targets: {}};

const browser = await chromium.launch({headless: true, args: ['--no-sandbox']});
try {
  for (const target of targets) {
    const input = path.join(targetsRoot, target);
    const htmlPath = path.join(input, 'document.html');
    const planPath = path.join(input, 'plan.json');
    if (!fs.existsSync(htmlPath) || !fs.existsSync(planPath)) {
      report.targets[target] = {status: 'missing', detail: 'plan.json or document.html missing'};
      continue;
    }
    const plan = JSON.parse(fs.readFileSync(planPath, 'utf8'));
    const expectedDeclarations = declarationsOf(plan).length;
    const views = {};
    for (const [name, width] of [['htmlNarrow', 360], ['htmlWide', 1200]]) {
      const page = await browser.newPage({viewport: {width, height: 900}, deviceScaleFactor: 1});
      const pageErrors = [];
      page.on('pageerror', error => pageErrors.push(String(error)));
      try {
        await page.goto(pathToFileURL(htmlPath).toString(), {waitUntil: 'load'});
        await page.evaluate(() => document.fonts.ready);
        const metrics = await page.evaluate(() => ({
          viewport: innerWidth,
          documentScrollWidth: document.documentElement.scrollWidth,
          bodyScrollWidth: document.body.scrollWidth,
          declarations: document.querySelectorAll('.leanprint-declaration').length,
          fields: document.querySelectorAll('.structure-field').length,
          scopes: document.querySelectorAll('.logic-scope').length,
          groups: document.querySelectorAll('.logic-group').length,
          katex: document.querySelectorAll('.katex').length,
          katexErrors: document.querySelectorAll('.katex-error').length,
          fallback: document.querySelectorAll('.lean-fallback').length,
          scrollableFormulas: [...document.querySelectorAll('.formula')].filter(node => node.scrollWidth > node.clientWidth + 1).length,
        }));
        const screenshot = path.join(evidenceRoot, `${target}-${width}.png`);
        await page.screenshot({path: screenshot, animations: 'disabled'});
        let scopeScreenshot = null;
        const lastScope = page.locator('.logic-scope').last();
        if (await lastScope.count()) {
          await lastScope.scrollIntoViewIfNeeded();
          scopeScreenshot = path.join(evidenceRoot, `${target}-${width}-scope.png`);
          await page.screenshot({path: scopeScreenshot, animations: 'disabled'});
        }
        views[name] = {status: metrics.documentScrollWidth <= width && metrics.bodyScrollWidth <= width
          && pageErrors.length === 0
          && metrics.katexErrors === 0 && metrics.declarations === expectedDeclarations ? 'pass' : 'fail',
          expectedDeclarations, metrics, pageErrors,
          screenshot: path.relative(ROOT, screenshot),
          scopeScreenshot: scopeScreenshot ? path.relative(ROOT, scopeScreenshot) : null};
      } catch (error) {
        views[name] = {status: 'fail', detail: String(error)};
      } finally { await page.close(); }
    }
    report.targets[target] = {status: Object.values(views).every(view => view.status === 'pass') ? 'measured' : 'fail',
      ...views};
    process.stdout.write(`${target}: ${views.htmlNarrow.status}/${views.htmlWide.status}\n`);
  }
} finally { await browser.close(); }

const reportPath = path.join(evidenceRoot, 'report.json');
fs.writeFileSync(reportPath, JSON.stringify(report, null, 2) + '\n');
process.stdout.write(`${reportPath}\n`);
if (Object.values(report.targets).some(entry => entry.status !== 'measured')) process.exitCode = 1;
