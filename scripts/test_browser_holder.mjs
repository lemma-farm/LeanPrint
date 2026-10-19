/** Render tests/review/HolderExtremum.lean's actual exported plan in Chromium.
 * Usage: node scripts/test_browser_holder.mjs PLAN.json OUTPUT_DIRECTORY
 * Reuses installed Playwright, esbuild and KaTeX; adds no runtime dependency. */
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {createRequire} from 'node:module';
import {spawnSync} from 'node:child_process';

const root = path.resolve(import.meta.dirname, '..');
const require = createRequire(path.join(root, 'web/package.json'));
const {chromium} = require(process.env.PLAYWRIGHT_MODULE || 'playwright');
const [input, output] = process.argv.slice(2);
assert.ok(input && output, 'Supply the exported HolderExtremum plan and output directory');
const plan = JSON.parse(fs.readFileSync(input, 'utf8'));
assert.equal(plan.blocks[0].value.id, 'eHolderNorm');
fs.mkdirSync(output, {recursive: true});
const scratch = fs.mkdtempSync(path.join(os.tmpdir(), 'leanprint-holder-'));
let browser;
try {
  const bundle = path.join(scratch, 'runtime.js');
  const build = spawnSync(process.execPath, [path.join(root, 'scripts/build_browser_runtime.mjs'), bundle],
    {env: process.env, encoding: 'utf8'});
  assert.equal(build.status, 0, build.stderr || build.stdout);
  browser = await chromium.launch({headless: true, args: ['--no-sandbox']});
  const page = await browser.newPage();
  const results = [];
  for (const width of [1200, 700, 360]) {
    await page.setViewportSize({width, height: 800});
    await page.setContent('<style>body{margin:16px}</style><div id="mount"></div>');
    await page.addScriptTag({path: bundle});
    const result = await page.evaluate(async plan => {
      const clicks = [], previews = [];
      const mounted = window.LeanPrintRuntime.mountLeanPrint(document.querySelector('#mount'), plan, {
        onActivate: t => clicks.push(t), onPreview: t => previews.push(t),
      });
      await document.fonts.ready;
      const root = mounted.root;
      const markers = [...root.querySelectorAll('[data-lean-ref]')];
      for (const marker of markers) {
        marker.dispatchEvent(new MouseEvent('click', {bubbles: true}));
        marker.dispatchEvent(new PointerEvent('pointerover', {bubbles: true}));
      }
      const formula = root.querySelector('.formula');
      const overflow = formula.scrollWidth > formula.clientWidth + 2;
      formula.scrollLeft = formula.scrollWidth;
      const reachable = [...formula.querySelectorAll('.katex-html')].every(math =>
        math.getBoundingClientRect().right <= formula.getBoundingClientRect().right + 2);
      formula.scrollLeft = 0;
      return {width: innerWidth, pageWidth: document.documentElement.scrollWidth,
        markers: markers.length, clicks, previews, overflow, reachable,
        errors: root.querySelectorAll('.katex-error').length,
        tex: mounted.trace.filter(e => e.kind === 'formula').map(e => e.tex)};
    }, plan);
    assert.equal(result.errors, 0);
    assert.ok(result.pageWidth <= width + 2);
    assert.ok(result.markers > 20, 'Real typed navigation fragments must survive');
    assert.equal(result.clicks.length, result.markers);
    assert.deepEqual(result.previews, result.clicks);
    assert.ok(result.tex.includes(plan.blocks[0].value.displayBody.expr.tex));
    if (width >= 700) assert.equal(result.overflow, false);
    assert.ok(result.reachable, 'Narrow hosts must retain access to the complete formula');
    for (const binding of plan.blocks[0].value.context.filter(b => !b.isProp))
      assert.ok(result.clicks.some(t => t.bindingId === binding.id), `Lost binder ${binding.id}`);
    await page.screenshot({path: path.join(output, `browser-${width}.png`), fullPage: true});
    results.push(result);
  }
  fs.writeFileSync(path.join(output, 'browser.json'), JSON.stringify(results, null, 2) + '\n');
  console.log('eHolderNorm: PDF-plan TeX, navigation, and 3 browser widths checked');
} finally {
  if (browser) await browser.close();
  fs.rmSync(scratch, {recursive: true, force: true});
}
