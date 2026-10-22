/** Generate reproducible narrow/wide browser evidence for every pinned target.
 *
 * Usage: node scripts/browser_review.mjs [output/targets] [output/acceptance/browser]
 * PLAYWRIGHT_MODULE can point to an already installed Playwright package.
 * The report is measurement evidence; a reviewer must inspect screenshots.
 */
import fs from 'node:fs';
import path from 'node:path';
import {createHash} from 'node:crypto';
import {createRequire} from 'node:module';
import {pathToFileURL} from 'node:url';

const ROOT = path.resolve(import.meta.dirname, '..');
const require = createRequire(path.join(ROOT, 'web/package.json'));
let chromium;
try {
  ({chromium} = require(process.env.PLAYWRIGHT_MODULE || 'playwright'));
} catch {
  process.stderr.write('Playwright is unavailable. Set PLAYWRIGHT_MODULE to an installed Playwright package for browser review.\n');
  process.exit(2);
}

const targetsRoot = path.resolve(process.argv[2] || path.join(ROOT, 'output/targets'));
const evidenceRoot = path.resolve(process.argv[3] || path.join(ROOT, 'output/acceptance/browser'));
const targets = process.env.LEANPRINT_BROWSER_REVIEW_TARGETS
  ? process.env.LEANPRINT_BROWSER_REVIEW_TARGETS.split(',').filter(Boolean)
  : ['ckn-expressions', 'ckn-reference', 'ckn-targets', 'heat-targets',
    'kdv-targets', 'coarse-de-giorgi', 'coarse-de-giorgi-mathlib', 'navier-stokes'];
fs.mkdirSync(evidenceRoot, {recursive: true});
const report = {schema: 2, generatedAtUtc: new Date().toISOString(),
  targetRoot: targetsRoot, targets: {}};
const reportPath = path.join(evidenceRoot, 'report.json');
const save = () => fs.writeFileSync(reportPath, JSON.stringify(report, null, 2) + '\n');
const hashFile = async file => {
  const digest = createHash('sha256');
  for await (const chunk of fs.createReadStream(file)) digest.update(chunk);
  return digest.digest('hex');
};
save();

const browser = await chromium.launch({headless: true, args: ['--no-sandbox']});
try {
  for (const target of targets) {
    try {
    const input = path.join(targetsRoot, target);
    const htmlPath = path.join(input, 'document.html');
    const planPath = path.join(input, 'plan.json');
    const tracePath = path.join(input, 'document.html.trace.json');
    if (!fs.existsSync(htmlPath) || !fs.existsSync(planPath) || !fs.existsSync(tracePath)) {
      report.targets[target] = {status: 'missing',
        detail: 'plan.json, document.html or document.html.trace.json missing'};
      save();
      continue;
    }
    // The renderer's actual traversal trace is small even for a large plan.
    // Never parse a complete target plan in this visual-review process.
    const traceValue = JSON.parse(fs.readFileSync(tracePath, 'utf8'));
    const trace = Array.isArray(traceValue) ? traceValue : traceValue.trace;
    if (!Array.isArray(trace)) throw new Error(`${tracePath}: trace must be an array`);
    const expectedDeclarations = trace.filter(entry => entry.kind === 'declaration').length;
    const sourceHtmlSha256 = await hashFile(htmlPath);
    const documentHtml = {path: path.relative(ROOT, htmlPath),
      bytes: fs.statSync(htmlPath).size, sha256: sourceHtmlSha256};
    const documentPlan = {path: path.relative(ROOT, planPath),
      bytes: fs.statSync(planPath).size, sha256: await hashFile(planPath)};
    const views = {};
    for (const [name, width] of [['htmlNarrow', 360], ['htmlWide', 1200]]) {
      const page = await browser.newPage({viewport: {width, height: 900}, deviceScaleFactor: 1});
      // A full Navier document can take longer than Playwright's 30-second
      // default to parse; keep each operation bounded without mistaking that
      // default for a rendering failure.
      page.setDefaultTimeout(600_000);
      page.setDefaultNavigationTimeout(600_000);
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
        const screenshotSha256 = await hashFile(screenshot);
        let scopeScreenshot = null;
        let scopeScreenshotSha256 = null;
        const lastScope = page.locator('.logic-scope').last();
        if (await lastScope.count()) {
          await lastScope.scrollIntoViewIfNeeded();
          scopeScreenshot = path.join(evidenceRoot, `${target}-${width}-scope.png`);
          await page.screenshot({path: scopeScreenshot, animations: 'disabled'});
          scopeScreenshotSha256 = await hashFile(scopeScreenshot);
        }
        const lastDeclaration = page.locator('.leanprint-declaration').last();
        let bottomScreenshot = null;
        let bottomScreenshotSha256 = null;
        if (await lastDeclaration.count()) {
          await lastDeclaration.scrollIntoViewIfNeeded();
          bottomScreenshot = path.join(evidenceRoot, `${target}-${width}-bottom.png`);
          await page.screenshot({path: bottomScreenshot, animations: 'disabled'});
          bottomScreenshotSha256 = await hashFile(bottomScreenshot);
        }
        const iotaScreenshots = [];
        if (target === 'navier-stokes') {
          const ids = ['NavierStokes.GenericDifferentialPolynomial.fieldFactor_directional_eval',
            'NavierStokes.GenericDifferentialPolynomial.factorSupportAt_iff'];
          for (const [index, id] of ids.entries()) {
            const owner = page.locator(`.leanprint-declaration[data-declaration-id="${id}"]`);
            if (await owner.count() !== 1) throw new Error(`Missing iota review declaration ${id}`);
            await owner.scrollIntoViewIfNeeded();
            const file = path.join(evidenceRoot, `${target}-${width}-iota-${index + 1}.png`);
            await page.screenshot({path: file, animations: 'disabled'});
            iotaScreenshots.push({declarationId: id, path: path.relative(ROOT, file),
              sha256: await hashFile(file)});
          }
        }
        const setBuilderScreenshots = [];
        if (target === 'coarse-de-giorgi') {
          const ids = ['AnalysisDefsTargets.CoarseDeGiorgi.weightedSolutions',
            'AnalysisDefsTargets.CoarseDeGiorgi.weightedSubsolutions'];
          for (const [index, id] of ids.entries()) {
            const owner = page.locator(`.leanprint-declaration[data-declaration-id="${id}"]`);
            if (await owner.count() !== 1) throw new Error(`Missing set-builder review declaration ${id}`);
            await owner.scrollIntoViewIfNeeded();
            const file = path.join(evidenceRoot, `${target}-${width}-set-builder-${index + 1}.png`);
            await page.screenshot({path: file, animations: 'disabled'});
            setBuilderScreenshots.push({declarationId: id, path: path.relative(ROOT, file),
              sha256: await hashFile(file)});
          }
        }
        views[name] = {status: metrics.documentScrollWidth <= width && metrics.bodyScrollWidth <= width
          && pageErrors.length === 0
          && metrics.katexErrors === 0 && metrics.declarations === expectedDeclarations ? 'pass' : 'fail',
          expectedDeclarations, metrics, pageErrors, sourceHtmlSha256,
          screenshot: path.relative(ROOT, screenshot),
          screenshotSha256,
          scopeScreenshot: scopeScreenshot ? path.relative(ROOT, scopeScreenshot) : null,
          scopeScreenshotSha256,
          bottomScreenshot: bottomScreenshot ? path.relative(ROOT, bottomScreenshot) : null,
          bottomScreenshotSha256, iotaScreenshots, setBuilderScreenshots,
          inspected: false};
      } catch (error) {
        views[name] = {status: 'fail', detail: String(error), sourceHtmlSha256,
          inspected: false};
      } finally { await page.close(); }
    }
    const unchanged = await hashFile(htmlPath) === sourceHtmlSha256;
    report.targets[target] = {status: unchanged && Object.values(views).every(view => view.status === 'pass')
      ? 'measured' : 'fail', documentHtml, documentPlan,
      ...(unchanged ? {} : {detail: 'document.html changed while screenshots were captured'}),
      ...views};
    save();
    process.stdout.write(`${target}: ${views.htmlNarrow.status}/${views.htmlWide.status}\n`);
    } catch (error) {
      report.targets[target] = {status: 'fail', detail: String(error)};
      save();
      process.stdout.write(`${target}: failed (${error})\n`);
    }
  }
} finally { await browser.close(); }

save();
process.stdout.write(`${reportPath}\n`);
if (Object.values(report.targets).some(entry => entry.status !== 'measured')) process.exitCode = 1;
