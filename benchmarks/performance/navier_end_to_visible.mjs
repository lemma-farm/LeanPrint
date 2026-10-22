/** One honest Navier source-export → plan → browser-visible observation.
 *
 * PLAYWRIGHT_MODULE=... LD_LIBRARY_PATH=... node benchmarks/performance/navier_end_to_visible.mjs
 *
 * Dependencies are the already-built .local Lean modules and generated browser
 * bundle. The frozen wrapper is copied with only its output path rewritten.
 * All generated legacy/plan bytes live in one disposable task-owned directory.
 */
import fs from 'node:fs';
import http from 'node:http';
import os from 'node:os';
import path from 'node:path';
import {createHash} from 'node:crypto';
import {spawn, execFileSync} from 'node:child_process';
import {createRequire} from 'node:module';
import {performance} from 'node:perf_hooks';

const root = path.resolve(import.meta.dirname, '../..');
const require = createRequire(path.join(root, 'web/package.json'));
const {chromium} = require(process.env.PLAYWRIGHT_MODULE || 'playwright');
const wrapperPath = path.join(root, 'tests/corpus/analysisdefs/targets/NavierStokes.lean');
const snapshotPath = path.join(root,
  'tests/corpus/liveverso/benchmarks/fixtures/navier-stokes/NavierStokes.lean');
const expandedPath = path.join(root, '.local/migration-source/AnalysisDefsTargets/NavierStokes.lean');
const bundlePath = path.join(root, 'web/dist/leanprint-runtime.js');
const targetPlanPath = path.join(root, 'output/targets/navier-stokes/plan.json');
const reportPath = path.resolve(process.argv[2]
  || path.join(root, 'output/acceptance/browser/navier-end-to-visible.json'));
const timeoutMs = Number(process.env.LEANPRINT_NAVIER_E2E_TIMEOUT_MS || 600_000);
const round = value => Math.round(value * 100) / 100;
async function withTimeout(promise, label) {
  let timer;
  try {
    return await Promise.race([promise, new Promise((_resolve, reject) => {
      timer = setTimeout(() => reject(new Error(`${label} exceeded ${timeoutMs}ms`)), timeoutMs);
    })]);
  } finally { clearTimeout(timer); }
}
const sha256 = bytes => createHash('sha256').update(bytes).digest('hex');
const hashFile = async file => {
  const hash = createHash('sha256');
  for await (const chunk of fs.createReadStream(file)) hash.update(chunk);
  return hash.digest('hex');
};
const describe = async file => ({path: path.relative(root, file),
  bytes: fs.statSync(file).size, sha256: await hashFile(file)});
const report = {schema: 1, status: 'running', generatedAtUtc: new Date().toISOString(),
  method: 'One warm-dependency source wrapper export, canonical Lean plan conversion, then local-HTTP Chromium fetch/parse/KaTeX/Shadow DOM mount through font readiness and two animation frames',
  limitation: 'One end-to-visible observation; Lean dependencies were already built. Browser startup, local file/OS cache, source export, planning and browser projection are included; this is not a cold toolchain build or an editor startup measurement.',
  inputs: {}, stages: {}};
const save = () => {
  fs.mkdirSync(path.dirname(reportPath), {recursive: true});
  fs.writeFileSync(reportPath, JSON.stringify(report, null, 2) + '\n');
};
save();

let scratch;
let server;
let browser;
const preflightStarted = performance.now();
let pipelineStarted;
async function runLean(label, args, env, logPath) {
  const started = performance.now();
  const output = fs.createWriteStream(logPath);
  let tail = '';
  const result = await new Promise((resolve, reject) => {
    const child = spawn('lean', args, {cwd: root, env, timeout: timeoutMs});
    child.on('error', reject);
    for (const stream of [child.stdout, child.stderr]) stream.on('data', chunk => {
      output.write(chunk);
      tail = (tail + chunk.toString()).slice(-4000);
    });
    child.on('close', (code, signal) => resolve({code, signal}));
  });
  await new Promise(resolve => output.end(resolve));
  const elapsed = round(performance.now() - started);
  report.stages[label] = {wallMs: elapsed, exitCode: result.code, signal: result.signal,
    outputTail: tail.slice(-1500)};
  save();
  if (result.code !== 0) throw new Error(`${label} failed (exit ${result.code}, signal ${result.signal})`);
}

try {
  for (const file of [wrapperPath, snapshotPath, expandedPath, bundlePath, targetPlanPath])
    if (!fs.existsSync(file)) throw new Error(`Required frozen input missing: ${file}`);
  report.inputs.wrapper = await describe(wrapperPath);
  report.inputs.sourceSnapshot = await describe(snapshotPath);
  report.inputs.expandedSource = await describe(expandedPath);
  report.inputs.browserBundle = await describe(bundlePath);
  report.inputs.finalTargetPlan = await describe(targetPlanPath);
  const environment = JSON.parse(execFileSync('python3', ['scripts/build.py', '--env'],
    {cwd: root, encoding: 'utf8'}));
  const leanEnv = {...process.env, LEAN_PATH: environment.LEAN_PATH};
  scratch = fs.mkdtempSync(path.join(os.tmpdir(), 'leanprint-navier-e2e-'));
  const legacyPath = path.join(scratch, 'legacy.json');
  const planPath = path.join(scratch, 'plan.json');
  const timedWrapperPath = path.join(scratch, 'NavierStokesTimed.lean');
  const wrapper = fs.readFileSync(wrapperPath, 'utf8');
  const oldDestination = '"output/pdf/navier-stokes.json"';
  if (wrapper.split(oldDestination).length !== 2)
    throw new Error('Frozen Navier wrapper has no unique export destination');
  const timedWrapper = wrapper.replace(oldDestination, JSON.stringify(legacyPath));
  fs.writeFileSync(timedWrapperPath, timedWrapper);
  report.inputs.timedWrapper = {sha256: sha256(timedWrapper),
    edit: 'Only the #export_document output path differs from the frozen wrapper'};
  report.preflightWallMs = round(performance.now() - preflightStarted);
  save();

  pipelineStarted = performance.now();
  await runLean('sourceExport', [timedWrapperPath], leanEnv, path.join(scratch, 'source-export.log'));
  if (!fs.existsSync(legacyPath)) throw new Error('Lean source export did not write legacy JSON');
  report.artifacts = {legacy: {bytes: fs.statSync(legacyPath).size}};
  save();
  await runLean('migrationAndPlanning', ['--run', path.join(root, 'scripts/Convert.lean'),
    legacyPath, planPath], leanEnv, path.join(scratch, 'convert.log'));
  if (!fs.existsSync(planPath)) throw new Error('Canonical conversion did not write plan JSON');
  report.artifacts.plan = {bytes: fs.statSync(planPath).size};
  save();

  server = http.createServer((request, response) => {
    if (request.url === '/plan') {
      response.writeHead(200, {'content-type': 'application/json; charset=utf-8',
        'content-length': fs.statSync(planPath).size, 'cache-control': 'no-store'});
      fs.createReadStream(planPath).pipe(response);
    } else if (request.url === '/') {
      response.writeHead(200, {'content-type': 'text/html; charset=utf-8'});
      response.end('<!doctype html><html><body><div id="panel">static fallback</div></body></html>');
    } else { response.writeHead(404); response.end('missing'); }
  });
  await new Promise(resolve => server.listen(0, '127.0.0.1', resolve));
  const origin = `http://127.0.0.1:${server.address().port}`;
  let started = performance.now();
  browser = await chromium.launch({headless: true, args: ['--no-sandbox']});
  report.stages.browserLaunch = {wallMs: round(performance.now() - started),
    chromiumVersion: browser.version()};
  save();
  const page = await browser.newPage({viewport: {width: 1200, height: 900}});
  page.setDefaultTimeout(timeoutMs);
  const pageErrors = [];
  page.on('pageerror', error => pageErrors.push(String(error)));
  await page.goto(origin, {waitUntil: 'load'});
  started = performance.now();
  await page.addScriptTag({path: bundlePath});
  report.stages.bundleLoad = {wallMs: round(performance.now() - started)};
  save();
  started = performance.now();
  const visible = await withTimeout(page.evaluate(async url => {
    const round = value => Math.round(value * 100) / 100;
    const browserStarted = performance.now();
    const response = await fetch(url, {cache: 'no-store'});
    if (!response.ok) throw new Error(`Plan fetch failed: HTTP ${response.status}`);
    const plan = await response.json();
    const parsed = performance.now();
    const expectedDeclarations = window.LeanPrintRuntime.declarationsOf(plan).length;
    const mounted = window.LeanPrintRuntime.mountLeanPrint(
      document.getElementById('panel'), plan, {});
    const committed = performance.now();
    await document.fonts.ready;
    await new Promise(resolve => requestAnimationFrame(() => requestAnimationFrame(resolve)));
    const painted = performance.now();
    return {schema: plan.schema, contractVersion: plan.contractVersion,
      expectedDeclarations, declarations: mounted.root.querySelectorAll('.leanprint-declaration').length,
      katexErrors: mounted.root.querySelectorAll('.katex-error').length,
      visible: mounted.root.getBoundingClientRect().height > 0,
      fonts: document.fonts.status, fetchParseMs: round(parsed - browserStarted),
      mountMs: round(committed - parsed), visibleAfterParseMs: round(painted - parsed)};
  }, `${origin}/plan`), 'Browser fetch, parse, mount, and visible frame');
  report.stages.browserFetchParseAndVisible = {wallMs: round(performance.now() - started),
    ...visible, pageErrors};
  report.endToVisibleWallMs = round(performance.now() - pipelineStarted);
  // Indexing and mounting above already enforce the shared strict plan contract.
  report.status = visible.declarations === visible.expectedDeclarations
    && visible.katexErrors === 0 && visible.visible && visible.fonts === 'loaded'
    && pageErrors.length === 0 ? 'pass' : 'fail';
  // Evidence hashing happens after the visible clock stops. It is not part of
  // the user-visible pipeline being measured.
  report.artifacts.legacy.sha256 = await hashFile(legacyPath);
  report.artifacts.plan.sha256 = await hashFile(planPath);
  report.artifacts.planMatchesFinalTarget = report.artifacts.plan.sha256
    === report.inputs.finalTargetPlan.sha256;
  save();
  console.log(JSON.stringify({status: report.status, report: reportPath,
    endToVisibleWallMs: report.endToVisibleWallMs,
    sourceExportMs: report.stages.sourceExport.wallMs,
    planningMs: report.stages.migrationAndPlanning.wallMs,
    browserMs: report.stages.browserFetchParseAndVisible.wallMs,
    declarations: visible.declarations, planMatchesFinalTarget: report.artifacts.planMatchesFinalTarget}));
  if (report.status !== 'pass') process.exitCode = 1;
} catch (error) {
  report.status = 'fail';
  report.error = String(error);
  report.endToFailureWallMs = round(performance.now() - (pipelineStarted ?? preflightStarted));
  save();
  process.stderr.write(`${error}\nEvidence: ${reportPath}\n`);
  process.exitCode = 1;
} finally {
  try { await browser?.close(); } catch (error) { report.browserCleanupError = String(error); }
  if (server) await new Promise(resolve => server.close(resolve));
  if (scratch) fs.rmSync(scratch, {recursive: true, force: true});
  save();
}
