/* Real Chromium layout and explicit-reference event probe. */
const fs = require('node:fs');
const path = require('node:path');
const {pathToFileURL} = require('node:url');
const {chromium} = require(process.env.PLAYWRIGHT_MODULE);
const ts = require(process.env.TYPESCRIPT_MODULE);

const htmlPath = process.argv[2];
if (!htmlPath) throw new Error('usage: node browser_probe.cjs DOCUMENT.html');
const source = fs.readFileSync(path.resolve(__dirname, '../../web/navigation.ts'), 'utf8');
const compiled = ts.transpileModule(source, {compilerOptions: {
  target: ts.ScriptTarget.ES2020, module: ts.ModuleKind.CommonJS,
}}).outputText;

(async () => {
  const browser = await chromium.launch({headless: true, args: ['--no-sandbox']});
  try {
    const results = [];
    for (const width of [360, 1200]) {
      const page = await browser.newPage({viewport: {width, height: 900}});
      await page.goto(pathToFileURL(path.resolve(htmlPath)).toString());
      await page.addScriptTag({content: `const module={exports:{}};const exports=module.exports;${compiled};window.attachNavigation=module.exports.attachNavigation;`});
      await page.evaluate(() => {
        window.navigationEvents = [];
        window.detachNavigation = window.attachNavigation(document.querySelector('main'),
          (target, action) => window.navigationEvents.push({id: target.id, action}));
      });
      const refs = await page.locator('[data-lean-ref]').evaluateAll(elements => elements.map(e => e.getAttribute('data-lean-ref')));
      for (const id of ['120', '121']) {
        await page.locator(`[data-lean-ref="${id}"]`).hover();
        await page.locator(`[data-lean-ref="${id}"]`).click();
      }
      const metrics = await page.evaluate(() => ({
        viewport: innerWidth,
        documentScrollWidth: document.documentElement.scrollWidth,
        bodyScrollWidth: document.body.scrollWidth,
        scopeCount: document.querySelectorAll('.logic-scope').length,
        errorCount: document.querySelectorAll('.katex-error').length,
        events: window.navigationEvents,
      }));
      results.push({width, refs, ...metrics});
      await page.close();
    }
    console.log(JSON.stringify(results));
  } finally { await browser.close(); }
})().catch(error => {console.error(error); process.exitCode = 1;});
