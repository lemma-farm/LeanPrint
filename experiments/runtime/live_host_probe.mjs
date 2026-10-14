/** Bounded browser host composition with actual unsaved Lean compilation.
 * Run only after the coordinated .local build is stable:
 * PLAYWRIGHT_MODULE=... node experiments/runtime/live_host_probe.mjs
 * The editor/prose provider is modeled by a host callback; this does not parse
 * Verso prose or implement an editor product.
 */
import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import fs from 'node:fs';
import {mkdtemp, readFile, rm, writeFile} from 'node:fs/promises';
import os from 'node:os';
import path from 'node:path';
import {pathToFileURL} from 'node:url';
import {performance} from 'node:perf_hooks';
import {createRequire} from 'node:module';
import {LivePlanClient, sourceHash} from '../../web/live.ts';
import {createLeanCompiler} from '../../web/lean-compiler.ts';

const require = createRequire(import.meta.url);
const {chromium} = require(process.env.PLAYWRIGHT_MODULE || 'playwright');
const root = path.resolve(import.meta.dirname, '../..');
const bundle = path.join(root, 'web/dist/leanprint-runtime.js');
const reportPath = path.resolve(process.argv[2]
  || path.join(root, 'output/acceptance/browser/live-host.json'));
const build = path.join(root, '.local/build/lib/lean');
assert.ok(fs.existsSync(path.join(build, 'LeanPrint/Compile.olean')),
  'run the coordinated Lean build before this read-only integration probe');
assert.ok(fs.existsSync(bundle), 'build the opt-in browser bundle first');
const environment = JSON.parse(execFileSync('python3', ['scripts/build.py', '--env'],
  {cwd: root, encoding: 'utf8'}));
const scratch = await mkdtemp(path.join(os.tmpdir(), 'leanprint-live-host-'));
const sourcePath = path.join(scratch, 'Unsaved.lean');
const diskSource = 'def diskOnly : Nat := 7\n';
const oldSource = 'import LeanPrint.Compile\nimport LeanTeX.Builtins\n'
  + '@[tex] theorem liveOld (n : Nat) : n = n := rfl\n';
const slowSleepMs = 1200;
const newSource = 'import LeanPrint.Compile\nimport LeanTeX.Builtins\n'
  + `#eval IO.sleep ${slowSleepMs}\n`
  + '@[tex] theorem liveNew (u : Nat) : u = u := rfl\n';
const sha256 = bytes => createHash('sha256').update(bytes).digest('hex');
const saveStatus = report => {
  fs.mkdirSync(path.dirname(reportPath), {recursive: true});
  fs.writeFileSync(reportPath, JSON.stringify(report, null, 2) + '\n');
};
saveStatus({schema: 1, status: 'running', generatedAtUtc: new Date().toISOString()});
let browser;
try {
  await writeFile(sourcePath, diskSource);
  const compiler = await createLeanCompiler({cwd: root, leanPath: environment.LEAN_PATH,
    profile: 'pretty-v1', mode: 'pretty', timeoutMs: 60_000,
    dependencyIdentityFiles: [path.join(root, 'lean-toolchain'),
      path.join(build, 'LeanPrint/Compile.sha256'),
      path.join(build, 'LeanTeX/Builtins.sha256')]});
  const gate = new LivePlanClient();
  browser = await chromium.launch({headless: true, args: ['--no-sandbox']});
  const page = await browser.newPage({viewport: {width: 1200, height: 900}});
  const pageErrors = [];
  page.on('pageerror', error => pageErrors.push(String(error)));
  await page.setContent('<!doctype html><html><body><article id="prose"></article>'
    + '<div id="mathStatus" role="status" aria-live="polite"></div>'
    + '<div id="mathPanel">No mathematical view yet</div></body></html>');
  await page.addScriptTag({path: bundle});
  await page.exposeFunction('compileSnapshot', async ({version, sourceText}) => {
    const snapshot = {uri: pathToFileURL(sourcePath).href, session: 'unsaved-browser-host',
      version, sourceText, sourceHash: await sourceHash(sourceText),
      selectionKey: 'document', ...compiler.context};
    let accepted;
    const published = await gate.request(snapshot, compiler.compile, result => {
      accepted = {snapshot: result.snapshot, plan: result.plan};
    });
    return published ? {published, ...accepted} : {published: false};
  });
  await page.evaluate(() => {
    window.hostEvents = [];
    window.hostUpdate = ({version, sourceText, proseText}) => {
      const started = performance.now();
      window.hostVersion = version;
      // Prose is supplied by the surrounding host/editor model. It is never
      // blocked by Lean compilation or reconstructed from the math plan.
      document.getElementById('prose').textContent = proseText;
      const status = document.getElementById('mathStatus');
      status.textContent = `Mathematical view stale for version ${version}`;
      status.dataset.state = 'stale';
      window.hostEvents.push({version, event: 'prose-update', at: performance.now(), started});
      void window.compileSnapshot({version, sourceText}).then(async result => {
        if (!result.published || window.hostVersion !== version) return;
        const panel = document.getElementById('mathPanel');
        const mounted = window.LeanPrintRuntime.mountLeanPrint(panel, result.plan, {});
        await document.fonts.ready;
        await new Promise(resolve => requestAnimationFrame(() => requestAnimationFrame(resolve)));
        // Check once more after asynchronous font/frame waits.
        if (window.hostVersion !== version) return;
        status.textContent = `Mathematical view current for version ${version}`;
        status.dataset.state = 'current';
        window.hostEvents.push({version, event: 'math-current', at: performance.now(),
          planSchema: result.plan.schema,
          declarationCount: mounted.root.querySelectorAll('.leanprint-declaration').length});
      }).catch(error => {
        if (window.hostVersion !== version) return;
        status.textContent = `Mathematical view failed for version ${version}`;
        status.dataset.state = 'error';
        window.hostEvents.push({version, event: 'error', message: String(error)});
      });
      return {started, proseUpdatedAt: performance.now(), state: status.dataset.state,
        prose: document.getElementById('prose').textContent};
    };
  });
  const old = await page.evaluate(sourceText => window.hostUpdate({version: 1,
    sourceText, proseText: 'Initial prose from the unsaved editor model.'}), oldSource);
  assert.equal(old.state, 'stale');
  await page.waitForFunction(() => document.getElementById('mathStatus').dataset.state === 'current'
    && window.hostVersion === 1, null, {timeout: 30_000});
  const oldMath = await page.evaluate(() => document.getElementById('mathPanel').shadowRoot
    .querySelector('main')?.textContent ?? '');
  assert.match(oldMath, /liveOld/);
  const nodeStart = performance.now();
  const fresh = await page.evaluate(sourceText => window.hostUpdate({version: 2,
    sourceText, proseText: 'Edited prose is visible while Lean is still compiling.'}), newSource);
  assert.equal(fresh.state, 'stale');
  assert.equal(fresh.prose, 'Edited prose is visible while Lean is still compiling.');
  const during = await page.evaluate(async () => {
    await new Promise(resolve => requestAnimationFrame(resolve));
    const panel = document.getElementById('mathPanel');
    return {state: document.getElementById('mathStatus').dataset.state,
      statusText: document.getElementById('mathStatus').textContent,
      prose: document.getElementById('prose').textContent,
      oldMathStillVisible: panel.shadowRoot?.querySelector('main')?.textContent.includes('liveOld'),
      errors: panel.shadowRoot?.querySelectorAll('.katex-error').length ?? null,
      at: performance.now()};
  });
  assert.equal(during.state, 'stale');
  assert.match(during.statusText, /stale for version 2/);
  assert.equal(during.oldMathStillVisible, true);
  assert.equal(during.errors, 0);
  assert.ok(during.at - fresh.started < slowSleepMs,
    'prose frame must appear before the deliberate Lean sleep completes');
  await page.waitForFunction(() => document.getElementById('mathStatus').dataset.state === 'current'
    && window.hostVersion === 2, null, {timeout: 30_000});
  const mathDoneWallMs = performance.now() - nodeStart;
  const finished = await page.evaluate(() => ({
    events: window.hostEvents,
    math: document.getElementById('mathPanel').shadowRoot.querySelector('main').textContent,
    status: document.getElementById('mathStatus').textContent,
    errors: document.getElementById('mathPanel').shadowRoot.querySelectorAll('.katex-error').length,
  }));
  assert.match(finished.math, /liveNew/);
  assert.doesNotMatch(finished.math, /liveOld|diskOnly/);
  assert.equal(finished.errors, 0);
  assert.equal(pageErrors.length, 0);
  assert.equal(await readFile(sourcePath, 'utf8'), diskSource);
  assert.deepEqual(gate.workload, {running: 0, pending: 0});
  const proseEvent = finished.events.find(event => event.version === 2 && event.event === 'prose-update');
  const mathEvent = finished.events.find(event => event.version === 2 && event.event === 'math-current');
  assert.ok(mathEvent && proseEvent);
  const report = {schema: 1, status: 'pass', generatedAtUtc: new Date().toISOString(),
    scope: 'Actual unsaved Lean stdin compilation through LivePlanClient and a browser host fixture; prose is supplied by host/editor model, not parsed by this probe.',
    input: {oldSourceSha256: sha256(oldSource), newSourceSha256: sha256(newSource),
      diskSourceSha256: sha256(diskSource), deliberateLeanSleepMs: slowSleepMs,
      dependencyFingerprint: compiler.context.dependencyFingerprint,
      bundleSha256: sha256(fs.readFileSync(bundle))},
    evidence: {proseUpdateSyncMs: Math.round((fresh.proseUpdatedAt - fresh.started) * 100) / 100,
      proseFirstFrameMs: Math.round((during.at - fresh.started) * 100) / 100,
      mathCurrentBrowserMs: Math.round((mathEvent.at - fresh.started) * 100) / 100,
      mathDoneWallMs: Math.round(mathDoneWallMs * 100) / 100,
      staleMathAndVisibleProseAtFirstFrame: true, diskSourceUnchanged: true,
      katexErrors: finished.errors, browserErrors: pageErrors.length,
      declarations: finished.events.find(event => event.version === 2
        && event.event === 'math-current')?.declarationCount}};
  saveStatus(report);
  console.log(JSON.stringify({report: reportPath, ...report.evidence}));
} catch (error) {
  saveStatus({schema: 1, status: 'fail', generatedAtUtc: new Date().toISOString(),
    error: String(error)});
  throw error;
} finally {
  await browser?.close();
  await rm(scratch, {recursive: true, force: true});
}
