/** Measure real large selected packets emitted by DeclarationPhases.lean.
 * Reuses installed browser/build dependencies. No editor transport, owner build,
 * process startup, or cold-cache claim is included in the stage timings.
 */
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {createHash} from 'node:crypto';
import {createRequire} from 'node:module';

const root = path.resolve(import.meta.dirname, '..');
const require = createRequire(path.join(root, 'web/package.json'));
const {chromium} = require(process.env.PLAYWRIGHT_MODULE || 'playwright');
const esbuild = require(process.env.ESBUILD_MODULE || 'esbuild');
const katexModule = require.resolve(process.env.KATEX_MODULE || 'katex');
const directory = path.resolve(process.argv[2] || path.join(root, 'output/host-performance'));
const lean = JSON.parse(fs.readFileSync(path.join(directory, 'lean.json'), 'utf8'));
const cssPath = path.join(path.dirname(katexModule), 'katex.min.css');
const css = fs.readFileSync(cssPath, 'utf8').replace(/url\((?:['"]?)(fonts\/[^)'" ]+)(?:['"]?)\)/g,
  (_all, relative) => {
    const bytes = fs.readFileSync(path.join(path.dirname(cssPath), relative));
    const mime = relative.endsWith('.woff2') ? 'font/woff2' : relative.endsWith('.woff') ? 'font/woff' : 'font/ttf';
    return `url(data:${mime};base64,${bytes.toString('base64')})`;
  });
const built = await esbuild.build({stdin: {resolveDir: root, sourcefile: 'phase-benchmark.ts', contents: `
import {checkPlan} from './web/plan.ts';
import {renderCheckedPlan} from './web/render.ts';
import {katexRenderer} from './web/katex.ts';
import {attachNavigation} from './web/navigation.ts';
import katex from 'katex';
let detach = () => {};
export async function measure(text) {
  const t0 = performance.now();
  const plan = JSON.parse(text);
  const t1 = performance.now();
  const checked = checkPlan(plan);
  const t2 = performance.now();
  let katexMs = 0, formulaCount = 0;
  const renderMath = katexRenderer(katex);
  const rendered = renderCheckedPlan(checked, {interactiveReferences: true,
    renderMath: (...args) => {
      const start = performance.now();
      const html = renderMath(...args);
      katexMs += performance.now() - start;
      formulaCount++;
      return html;
    }});
  const t3 = performance.now();
  const parsed = new DOMParser().parseFromString(rendered.html, 'text/html');
  const content = document.importNode(parsed.querySelector('main'), true);
  document.querySelector('#component-style').textContent =
    [...parsed.querySelectorAll('head style')].map(x => x.textContent).join('\\n');
  const t4 = performance.now();
  detach();
  document.querySelector('#mount').replaceChildren(content);
  detach = attachNavigation(content, {onActivate() {}, onPreview() {}});
  const t5 = performance.now();
  content.getBoundingClientRect();
  const t6 = performance.now();
  await document.fonts.ready;
  await new Promise(resolve => requestAnimationFrame(() => requestAnimationFrame(resolve)));
  const t7 = performance.now();
  return {jsonParseMs:t1-t0, validationMs:t2-t1, projectionIncludingKatexMs:t3-t2,
    katexMs, projectionExcludingKatexMs:t3-t2-katexMs, domPreparationMs:t4-t3,
    domInsertionAndBindingsMs:t5-t4, layoutMs:t6-t5, nextPaintWaitMs:t7-t6,
    browserTotalMs:t7-t0, formulaCount, traceEvents:rendered.trace.length};
}
`}, bundle: true, write: false, platform: 'browser', format: 'iife', globalName: 'LeanPrintBench',
  alias: {katex: katexModule}});
const browser = await chromium.launch({headless: true, args: ['--no-sandbox']});
const report = {schema: 1, generatedAt: new Date().toISOString(),
  environment: {node: process.version, cpu: os.cpus()[0]?.model, platform: os.platform(),
    browser: browser.version(), lean: lean.toolchain},
  vocabularyEntries: lean.vocabularyEntries,
  sourceHashes: Object.fromEntries(['LeanPrint/Compiler.lean', 'LeanPrint/Export.lean',
    'experiments/performance/DeclarationPhases.lean', 'scripts/measure_declaration_phases.mjs',
    'web/plan.ts', 'web/render.ts', 'web/contract.ts'].map(file =>
      [file, createHash('sha256').update(fs.readFileSync(path.join(root, file))).digest('hex')])),
  methodology: 'Lean imports and context/request capture excluded; three compiler samples in one Lean process. Packet bytes are recorded per sample because fresh Lean binding IDs can differ; the browser measures the final packet and its SHA-256 is recorded. Browser reuses one page, discards one warmup per packet, then parses/validates/renders each of three samples anew. Data transfer to Chromium excluded. DOM insertion includes event binding; layout and two-frame wait reported separately. Not an editor latency or cold-cache benchmark.',
  cases: []};
const median = values => [...values].sort((a, b) => a-b)[Math.floor(values.length/2)];
const medians = samples => Object.fromEntries(Object.keys(samples[0]).map(key => [key, median(samples.map(s => s[key]))]));
try {
  const page = await browser.newPage({viewport: {width: 1200, height: 900}});
  const errors = [];
  page.on('pageerror', e => errors.push(String(e)));
  await page.setContent('<style id="component-style"></style><div id="mount"></div>');
  await page.addStyleTag({content: css});
  await page.addScriptTag({content: built.outputFiles[0].text});
  for (const item of lean.cases) {
    const bytes = fs.readFileSync(path.join(directory, item.packet));
    if (bytes.length !== item.bytes) throw new Error(`Packet changed: ${item.packet}`);
    const text = bytes.toString('utf8');
    await page.evaluate(text => window.LeanPrintBench.measure(text), text);
    const samples = [];
    for (let i = 0; i < 3; i++) samples.push(await page.evaluate(text => window.LeanPrintBench.measure(text), text));
    const result = {name: item.name, bytes: bytes.length,
      sha256: createHash('sha256').update(bytes).digest('hex'),
      compilerSamples: item.samples, compilerMedian: medians(item.samples),
      browserSamples: samples, browserMedian: medians(samples)};
    report.cases.push(result);
    console.log(JSON.stringify({name: result.name, bytes: result.bytes,
      compilerMedian: result.compilerMedian, browserMedian: result.browserMedian}));
  }
  if (errors.length) throw new Error(errors.join('\n'));
  fs.writeFileSync(path.join(directory, 'report.json'), JSON.stringify(report, null, 2)+'\n');
} finally { await browser.close(); }
