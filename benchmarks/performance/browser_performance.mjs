/** Browser-only, reproducible end-to-visible evidence for canonical plans.
 * PLAYWRIGHT_MODULE=... node benchmarks/performance/browser_performance.mjs \
 *   [SMALL_PLAN.json] [NAVIER_PLAN.json] [REPORT.json] [NAVIER_SOURCE.lean]
 * Fresh-context runs use three new browser contexts; warm runs reuse one page.
 * End-to-visible starts with bundle injection into an already-open blank page.
 * No Lean compilation, editor transport, or OS cold-cache time is claimed.
 */
import fs from 'node:fs';
import http from 'node:http';
import path from 'node:path';
import os from 'node:os';
import crypto from 'node:crypto';
import {performance} from 'node:perf_hooks';
import {createRequire} from 'node:module';

const projectRoot = path.resolve(import.meta.dirname, '../..');
const require = createRequire(path.join(projectRoot, 'web/package.json'));
let chromium;
try { ({chromium} = require(process.env.PLAYWRIGHT_MODULE || 'playwright')); }
catch {
  process.stderr.write('Browser timing requires installed Playwright. Set PLAYWRIGHT_MODULE to an installed package.\n');
  process.exit(2);
}

const smallPath = path.resolve(process.argv[2] || path.join(projectRoot, 'tests/fixtures/sample-plan.json'));
const largePath = path.resolve(process.argv[3] || path.join(projectRoot, 'output/targets/navier-stokes/plan.json'));
const largeName = path.basename(largePath) === 'plan.json'
  ? (path.basename(path.dirname(largePath)) === 'navier-stokes'
    ? 'navier' : path.basename(path.dirname(largePath)))
  : path.basename(largePath).replace(/(?:-plan)?\.json$/, '');
const reportPath = path.resolve(process.argv[4] || path.join(projectRoot, 'output/acceptance/browser/performance.json'));
const sourcePath = path.resolve(process.argv[5] || path.join(projectRoot,
  'tests/corpus/analysisdefs/targets/NavierStokes.lean'));
const smallSourcePath = process.env.LEANPRINT_BROWSER_PERFORMANCE_SMALL_SOURCE
  ? path.resolve(process.env.LEANPRINT_BROWSER_PERFORMANCE_SMALL_SOURCE) : null;
const snapshotPath = path.join(projectRoot,
  'tests/corpus/liveverso/benchmarks/fixtures/navier-stokes/NavierStokes.lean');
const expandedSourcePath = path.join(projectRoot,
  '.local/migration-source/AnalysisDefsTargets/NavierStokes.lean');
const bundlePath = path.join(projectRoot, 'web/dist/leanprint-runtime.js');
const hash = bytes => crypto.createHash('sha256').update(bytes).digest('hex');
async function hashFile(file) {
  const digest = crypto.createHash('sha256');
  for await (const chunk of fs.createReadStream(file)) digest.update(chunk);
  return digest.digest('hex');
}
const sourceEvidence = name => {
  if (name === 'small' && smallSourcePath && fs.existsSync(smallSourcePath)) {
    const bytes = fs.readFileSync(smallSourcePath);
    return {source: {path: path.relative(projectRoot, smallSourcePath),
      bytes: bytes.length, sha256: hash(bytes)}};
  }
  if (name !== largeName) return {};
  const result = {};
  if (fs.existsSync(sourcePath)) {
    const bytes = fs.readFileSync(sourcePath);
    result.source = {path: path.relative(projectRoot, sourcePath),
      bytes: bytes.length, sha256: hash(bytes)};
  }
  if (name === 'navier' && fs.existsSync(snapshotPath)) {
    const bytes = fs.readFileSync(snapshotPath);
    result.sourceSnapshot = {path: path.relative(projectRoot, snapshotPath),
      bytes: bytes.length, sha256: hash(bytes)};
  }
  if (name === 'navier' && fs.existsSync(expandedSourcePath)) {
    const bytes = fs.readFileSync(expandedSourcePath);
    result.expandedSource = {path: path.relative(projectRoot, expandedSourcePath),
      bytes: bytes.length, sha256: hash(bytes)};
  }
  return result;
};
const round = value => Math.round(value * 100) / 100;
const stats = values => {
  if (!values.length) return null;
  const sorted = [...values].sort((a, b) => a - b);
  return {min: round(sorted[0]), median: round(sorted[Math.floor(sorted.length / 2)]),
    max: round(sorted.at(-1)), mean: round(values.reduce((a, b) => a + b, 0) / values.length)};
};
const summarize = runs => Object.fromEntries(['fetchParseMs', 'fetchParseWallMs',
  'mountMs', 'visibleMs', 'totalWallMs', 'endToVisibleWallMs', 'bundleLoadWallMs']
  .map(key => [key, stats(runs.filter(run => run.status === 'pass')
  .map(run => run[key]).filter(Number.isFinite))]));

if (!fs.existsSync(bundlePath)) {
  process.stderr.write('Browser bundle missing. Run `npm ci --prefix web` and `npm run --prefix web build:browser` first.\n');
  process.exit(2);
}
const bundleBytes = fs.readFileSync(bundlePath);
const inputs = new Map([['small', smallPath], [largeName, largePath]]);
const server = http.createServer((request, response) => {
  const name = request.url?.startsWith('/plan/')
    ? decodeURIComponent(request.url.slice('/plan/'.length)) : null;
  if (name && inputs.has(name) && fs.existsSync(inputs.get(name))) {
    const file = inputs.get(name);
    response.writeHead(200, {'content-type': 'application/json; charset=utf-8',
      'content-length': fs.statSync(file).size, 'cache-control': 'no-store'});
    fs.createReadStream(file).pipe(response);
  } else if (request.url === '/') {
    response.writeHead(200, {'content-type': 'text/html; charset=utf-8'});
    response.end('<!doctype html><html><body><div id="panel">static fallback</div></body></html>');
  } else { response.writeHead(404); response.end('missing'); }
});
await new Promise(resolve => server.listen(0, '127.0.0.1', resolve));
const origin = `http://127.0.0.1:${server.address().port}`;
let browser;
try { browser = await chromium.launch({headless: true, args: ['--no-sandbox']}); }
catch (error) {
  server.close();
  fs.mkdirSync(path.dirname(reportPath), {recursive: true});
  fs.writeFileSync(reportPath, JSON.stringify({schema: 1,
    generatedAtUtc: new Date().toISOString(), status: 'browser-launch-failed',
    error: String(error), bundleSha256: hash(bundleBytes)}, null, 2) + '\n');
  process.stderr.write(`Browser launch failed; evidence written to ${reportPath}\n`);
  process.exit(1);
}
const report = {schema: 1, generatedAtUtc: new Date().toISOString(),
  method: 'Local HTTP streaming plan fetch + Chromium JSON parse, then browser renderPlan + KaTeX + Shadow DOM mount until document.fonts.ready and two animation frames',
  scope: 'Fresh context means new Chromium context/page in one reused browser process; OS file, process, and compiler caches may be warm. Each fresh context fetches/parses the plan in Chromium, with no plan object transported through Playwright CDP. Warm remounts reuse that parsed plan. End-to-visible wall time starts at bundle injection into an already-open blank page. Timings exclude Lean compilation, editor startup and live transport.',
  environment: {browserVersion: browser.version(), nodeVersion: process.version,
    platform: process.platform, arch: process.arch, cpu: os.cpus()[0]?.model ?? null,
    bundle: {path: path.relative(projectRoot, bundlePath), bytes: bundleBytes.length,
      sha256: hash(bundleBytes)}},
  cases: {}};
const writeReport = () => {
  fs.mkdirSync(path.dirname(reportPath), {recursive: true});
  fs.writeFileSync(reportPath, JSON.stringify(report, null, 2) + '\n');
};
writeReport();

async function setup(context) {
  const page = await context.newPage();
  const pageErrors = [];
  page.on('pageerror', error => pageErrors.push(String(error)));
  await page.goto(origin, {waitUntil: 'load'});
  const started = performance.now();
  await page.addScriptTag({path: bundlePath});
  return {page, pageErrors, bundleLoadWallMs: round(performance.now() - started)};
}

async function fetchPlan(page, name) {
  const started = performance.now();
  const result = await page.evaluate(async url => {
    const browserStarted = performance.now();
    const response = await fetch(url, {cache: 'no-store'});
    if (!response.ok) throw new Error(`Plan fetch failed: HTTP ${response.status}`);
    const plan = await response.json();
    window.leanprintPlan = plan;
    return {fetchParseMs: performance.now() - browserStarted, schema: plan.schema,
      contractVersion: plan.contractVersion,
      declarations: window.LeanPrintRuntime.declarationsOf(plan).length};
  }, `${origin}/plan/${encodeURIComponent(name)}`);
  return {...result, fetchParseMs: round(result.fetchParseMs),
    fetchParseWallMs: round(performance.now() - started)};
}

async function measure(page, pageErrors, expectedDeclarations, bundleLoadWallMs = null,
  fetched = null) {
  const started = performance.now();
  try {
    const browserResult = await page.evaluate(async expectedDeclarations => {
      const start = performance.now();
      const mounted = window.LeanPrintRuntime.mountLeanPrint(
        document.getElementById('panel'), window.leanprintPlan, {});
      const committed = performance.now();
      await document.fonts.ready;
      await new Promise(resolve => requestAnimationFrame(() => requestAnimationFrame(resolve)));
      const visible = performance.now();
      const main = mounted.root;
      return {mountMs: committed - start, visibleMs: visible - start,
        declarations: main.querySelectorAll('.leanprint-declaration').length,
        katex: main.querySelectorAll('.katex').length,
        katexErrors: main.querySelectorAll('.katex-error').length,
        visible: main.getBoundingClientRect().height > 0,
        fonts: document.fonts.status,
        expectedDeclarations};
    }, expectedDeclarations);
    const run = {...browserResult, mountMs: round(browserResult.mountMs),
      visibleMs: round(browserResult.visibleMs), totalWallMs: round(performance.now() - started),
      fetchParseMs: fetched?.fetchParseMs ?? null,
      fetchParseWallMs: fetched?.fetchParseWallMs ?? null,
      bundleLoadWallMs, pageErrors: [...pageErrors]};
    run.endToVisibleWallMs = fetched
      ? round((bundleLoadWallMs ?? 0) + fetched.fetchParseWallMs + run.totalWallMs) : null;
    run.status = run.declarations === expectedDeclarations && run.katexErrors === 0
      && run.visible && run.fonts === 'loaded' && run.pageErrors.length === 0 ? 'pass' : 'fail';
    return run;
  } catch (error) {
    return {status: 'fail', error: String(error),
      totalWallMs: round(performance.now() - started), bundleLoadWallMs,
      pageErrors: [...pageErrors]};
  }
}

try {
  const cases = process.env.LEANPRINT_BROWSER_PERFORMANCE_SMALL_ONLY === '1'
    ? [['small', smallPath]] : [['small', smallPath], [largeName, largePath]];
  for (const [name, inputPath] of cases) {
    if (!fs.existsSync(inputPath)) {
      report.cases[name] = {status: 'missing', path: inputPath,
        detail: 'Canonical plan has not been generated', ...sourceEvidence(name)};
      writeReport();
      process.stdout.write(`${name}: missing (${inputPath})\n`);
      continue;
    }
    const input = {path: path.relative(projectRoot, inputPath),
      bytes: fs.statSync(inputPath).size, sha256: await hashFile(inputPath),
      ...sourceEvidence(name)};
    const cold = [], warm = [];
    report.cases[name] = {status: 'running', input,
      freshContext: {runs: cold}, reusedContext: {runs: warm}};
    writeReport();
    for (let i = 0; i < 3; i++) {
      let context;
      try {
        context = await browser.newContext({viewport: {width: 1200, height: 900}});
        const {page, pageErrors, bundleLoadWallMs} = await setup(context);
        const fetched = await fetchPlan(page, name);
        if (input.schema === undefined) Object.assign(input, {schema: fetched.schema,
          contractVersion: fetched.contractVersion, declarations: fetched.declarations});
        if (fetched.schema !== input.schema || fetched.contractVersion !== input.contractVersion
            || fetched.declarations !== input.declarations)
          throw new Error('Fresh context parsed inconsistent plan metadata');
        cold.push({iteration: i + 1, ...await measure(page, pageErrors,
          input.declarations, bundleLoadWallMs, fetched)});
      } catch (error) { cold.push({iteration: i + 1, status: 'fail', error: String(error)}); }
      finally {
        if (context) {
          try { await context.close(); }
          catch (error) { cold.push({iteration: i + 1, status: 'cleanup-failed', error: String(error)}); }
        }
      }
      report.cases[name].freshContext.summary = summarize(cold);
      writeReport();
    }
    let context;
    try {
      context = await browser.newContext({viewport: {width: 1200, height: 900}});
      const {page, pageErrors, bundleLoadWallMs} = await setup(context);
      const fetched = await fetchPlan(page, name);
      if (input.schema === undefined) Object.assign(input, {schema: fetched.schema,
        contractVersion: fetched.contractVersion, declarations: fetched.declarations});
      if (fetched.schema !== input.schema || fetched.contractVersion !== input.contractVersion
          || fetched.declarations !== input.declarations)
        throw new Error('Reused context parsed inconsistent plan metadata');
      const warmup = await measure(page, pageErrors, input.declarations, bundleLoadWallMs, fetched);
      report.cases[name].reusedContext.warmup = warmup;
      writeReport();
      for (let i = 0; i < 5; i++) {
        warm.push({iteration: i + 1, ...await measure(page, pageErrors, input.declarations)});
        report.cases[name].reusedContext.summary = summarize(warm);
        writeReport();
      }
      report.cases[name] = {status: [...cold, ...warm, warmup].every(run => run.status === 'pass')
        ? 'measured' : 'fail', input, freshContext: {runs: cold, summary: summarize(cold)},
        reusedContext: {warmup, runs: warm, summary: summarize(warm)}};
    } catch (error) {
      report.cases[name] = {status: 'fail', input, freshContext: {runs: cold,
        summary: summarize(cold)}, error: String(error)};
    } finally {
      if (context) {
        try { await context.close(); }
        catch (error) {
          report.cases[name].status = 'fail';
          report.cases[name].cleanupError = String(error);
        }
      }
    }
    writeReport();
    process.stdout.write(`${name}: ${report.cases[name].status}\n`);
  }
} finally {
  try { await browser.close(); }
  finally { server.close(); }
}

writeReport();
process.stdout.write(`${reportPath}\n`);
if (Object.values(report.cases).some(value => value.status !== 'measured')) process.exitCode = 1;
