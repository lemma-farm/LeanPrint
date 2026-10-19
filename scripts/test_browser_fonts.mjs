/** Embedded/host-font parity, including prefixed offline publication assets.
 * Pass a native Verso katex asset directory to verify its font inventory too.
 */
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import http from 'node:http';
import {createRequire} from 'node:module';
import {spawnSync} from 'node:child_process';
import {fixturePlan} from '../web/test_fixtures.ts';

const root = path.resolve(import.meta.dirname, '..');
const require = createRequire(path.join(root, 'web/package.json'));
const playwright = require(process.env.PLAYWRIGHT_MODULE || 'playwright');
const katexDir = path.dirname(require.resolve(process.env.KATEX_MODULE || 'katex'));
const native = process.argv[2];
const scratch = fs.mkdtempSync(path.join(os.tmpdir(), 'leanprint-fonts-'));
const fontNames = fs.readdirSync(path.join(katexDir, 'fonts')).filter(name => name.endsWith('.woff2'));
let server;
try {
  if (native) for (const name of fontNames)
    assert.deepEqual(fs.readFileSync(path.join(native, 'fonts', name)),
      fs.readFileSync(path.join(katexDir, 'fonts', name)), `Native font matches runtime: ${name}`);
  for (const mode of ['embedded', 'external']) {
    const result = spawnSync(process.execPath, [path.join(root, 'scripts/build_browser_runtime.mjs'),
      path.join(scratch, mode + '.js'), ...(mode === 'external' ? ['-verso-data/katex/fonts/'] : [])],
    {env: process.env, encoding: 'utf8'});
    assert.equal(result.status, 0, result.stderr);
  }
  const plan = process.argv[3] ? JSON.parse(fs.readFileSync(process.argv[3], 'utf8')) : fixturePlan([{id: 'Example.fonts', displayBody: {kind: 'formula', expr: {
    tex: String.raw`\mathbb R^3\times\Omega\quad\mathcal A\quad\mathfrak g\quad\mathbf v\quad\sqrt{\frac{a}{b}}\quad\sum_{n=0}^{\infty}\int_0^1\partial_t u\,dt\leq\varepsilon`,
  }}}]);
  server = http.createServer((req, res) => {
    const url = new URL(req.url, 'http://localhost');
    if (url.pathname.endsWith('/index.html')) {
      res.setHeader('Content-Type', 'text/html');
      res.end('<!doctype html><link rel="stylesheet" href="-verso-data/katex/katex.css"><body style="margin:0"><div id="mount"></div>');
    } else if (url.pathname.endsWith('/runtime.js')) {
      res.setHeader('Content-Type', 'text/javascript');
      res.end(fs.readFileSync(path.join(scratch, url.searchParams.get('mode') + '.js')));
    } else {
      const prefix = '/harvest/paper/-verso-data/katex/';
      if (!url.pathname.startsWith(prefix)) { res.writeHead(404).end(); return; }
      const relative = url.pathname.slice(prefix.length);
      if (relative !== 'katex.css' && !fontNames.some(name => relative === 'fonts/' + name)) {
        res.writeHead(404).end(); return;
      }
      res.setHeader('Content-Type', relative.endsWith('.css') ? 'text/css' : 'font/woff2');
      res.end(fs.readFileSync(path.join(katexDir, relative)));
    }
  });
  await new Promise(resolve => server.listen(0, '127.0.0.1', resolve));
  const origin = `http://127.0.0.1:${server.address().port}`;
  for (const engine of process.env.PLAYWRIGHT_BROWSER ? [process.env.PLAYWRIGHT_BROWSER] : ['chromium', 'webkit']) {
    const browser = await playwright[engine].launch({headless: true,
      ...(process.env.PLAYWRIGHT_EXECUTABLE ? {executablePath: process.env.PLAYWRIGHT_EXECUTABLE} : {}),
      ...(engine === 'chromium' ? {args: ['--no-sandbox']} : {})});
    try {
      const results = [];
      const shots = [];
      for (const mode of ['embedded', 'external']) {
        const page = await browser.newPage({viewport: {width: 1000, height: 450}});
        const failures = [], errors = [], requests = [];
        page.on('requestfailed', r => failures.push(r.url()));
        page.on('pageerror', e => errors.push(e.message));
        page.on('request', r => requests.push(r.url()));
        if (engine === 'chromium') {
          const session = await page.context().newCDPSession(page);
          await session.send('Emulation.setCPUThrottlingRate', {rate: 6});
        }
        await page.goto(origin + '/harvest/paper/index.html#theorem-c');
        await page.addScriptTag({url: origin + '/harvest/paper/runtime.js?mode=' + mode});
        const result = await page.evaluate(async plan => {
          const container = document.querySelector('#mount');
          const start = performance.now();
          const mounted = LeanPrintRuntime.mountLeanPrint(container, plan);
          mounted.root.getBoundingClientRect();
          const firstMountMs = performance.now() - start;
          await document.fonts.ready;
          await Promise.all([...document.fonts].map(face => face.load()));
          await new Promise(resolve => requestAnimationFrame(() => requestAnimationFrame(resolve)));
          const math = mounted.root.querySelector('.katex');
          const metrics = [...math.querySelectorAll('.mord,.mop,.mrel')].map(node => {
            const box = node.getBoundingClientRect();
            return [node.textContent, box.x, box.y, box.width, box.height];
          });
          return {firstMountMs, metrics};
        }, plan);
        shots.push(await page.screenshot());
        const hosts = process.argv[3] ? 1 : 50;
        const repeatedMountMs = await page.evaluate(({plan, hosts}) => {
          const start = performance.now();
          for (let i = 0; i < hosts; i++) {
            const host = document.body.appendChild(document.createElement('div'));
            LeanPrintRuntime.mountLeanPrint(host, plan);
          }
          document.body.getBoundingClientRect();
          return performance.now() - start;
        }, {plan, hosts});
        assert.deepEqual(errors, []);
        assert.deepEqual(failures, []);
        assert.ok(requests.filter(url => url.endsWith('.woff2')).length > 0);
        assert.ok(requests.every(url => url.startsWith(origin + '/harvest/paper/')));
        assert.ok(!requests.some(url => /\.(ttf|woff)$/.test(url)));
        results.push({mode, firstMountMs: result.firstMountMs, repeatedMountMs, hosts,
          bytes: fs.statSync(path.join(scratch, mode + '.js')).size, metrics: result.metrics});
        await page.close();
      }
      assert.deepEqual(results[0].metrics, results[1].metrics, `${engine}: identical glyph positions and dimensions`);
      assert.ok(shots[0].equals(shots[1]), `${engine}: pixel-identical mathematics`);
      console.log(JSON.stringify({engine, cpuRate: engine === 'chromium' ? 6 : 1,
        fonts: fontNames.length, samples: results.map(({metrics, ...rest}) => rest)}));
    } finally { await browser.close(); }
  }
} finally {
  if (server) await new Promise(resolve => server.close(resolve));
  fs.rmSync(scratch, {recursive: true, force: true});
}
