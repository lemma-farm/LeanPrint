/** Migration checks against the current shared-plan renderer and live boundary.
 * Expectations are authored here, not copied from renderer snapshots. Frozen
 * LiveVerso source is read only for the inventory assertion.
 */
import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import os from 'node:os';
import path from 'node:path';
import {createRequire} from 'node:module';
import {fileURLToPath} from 'node:url';
import {renderPlan, referenceTex} from '../web/render.ts';
import {completeFixturePlan} from '../web/test_fixtures.ts';
import {LivePlanClient, compilerResult, sourceHash, SnapshotMismatchError,
  StaleVersionError} from '../web/live.ts';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const require = createRequire(import.meta.url);
const textMath = tex => `<span class="test-math">${tex}</span>`;
const leaf = (tex, leanFallback = null) => ({kind: 'formula', expr: {tex, leanFallback}});
const binding = (id, tex) => ({id, formula: {tex, leanFallback: null}});
function declaration(id, displayBody, extra = {}) {
  return {id, name: id, occurrenceKey: `source/0/${id}`, title: id, kind: 'theorem',
    doc: '', leanType: '', hasSorry: false, htmlMacros: {}, signature: null,
    displayBody, contextRows: [], fields: [], parents: [], ...extra};
}
function document(declarations, blocks = declarations.map(value => ({kind: 'declaration', value}))) {
  return completeFixturePlan({schema: 3, contractVersion: 1, title: 'Legacy corpus migration',
    assets: {texPreamble: '', htmlMacros: {}, glyphs: {}}, blocks, declarations});
}

test('all 65 frozen named tests have an explicit migration disposition', async () => {
  const manifest = JSON.parse(await fs.readFile(path.join(root, 'tests/corpus/manifest.json'), 'utf8'));
  const review = await fs.readFile(path.join(root, 'docs/reviews/WEB_CORPUS.md'), 'utf8');
  const listed = manifest.testFiles.filter(row => row.repository === 'liveverso'
    && row.relativeSource.endsWith('.ts') && row.assertionCount > 0);
  assert.equal(listed.reduce((total, row) => total + row.assertionCount, 0), 65);
  let mapped = 0;
  for (const row of listed) {
    const source = await fs.readFile(path.join(root, 'tests/corpus/liveverso', row.relativeSource), 'utf8');
    const titles = [...source.matchAll(/^\s*test\s*\(\s*['"]([^'"]+)['"]/gm)].map(m => m[1]);
    if (row.relativeSource.endsWith('/fullRender.test.ts')) titles.splice(0, titles.length,
      'native full Verso render: Core / Standalone');
    assert.equal(titles.length, row.assertionCount, row.relativeSource);
    for (const [index, title] of titles.entries()) {
      const key = `${row.relativeSource}#${index + 1}`;
      assert.ok(review.includes(`| \`${key}\` | ${title} |`), `Unmapped frozen test: ${key}`);
      mapped++;
    }
  }
  assert.equal(mapped, 65);
  assert.match(review, /shared-printer\.test\.ts.*not counted/i);
});

test('nested canonical scopes remain ordered; an archived plain formula stays a leaf', () => {
  const canonical = declaration('Logic.canonical', {
    kind: 'scope', label: 'For every', assumptions: false,
    bindings: [binding('x#1', 'x : X')], continuation: '', compactBody: false,
    joinNextScope: false, body: {
      kind: 'scope', label: 'Assume that', assumptions: true,
      bindings: [binding('h#2', 'P(x)')], continuation: '', compactBody: false,
      joinNextScope: false, body: leaf('Q(x)'),
    },
  });
  const plain = declaration('Logic.archived', leaf('\\forall x, P(x) \\Rightarrow Q(x)'));
  const {html, trace} = renderPlan(document([canonical, plain]), {renderMath: textMath});
  const scopes = trace.filter(e => e.kind === 'scope');
  assert.deepEqual(scopes.map(e => [e.label, e.binderIds]),
    [['For every', ['x#1']], ['Assume that', ['h#2']]]);
  assert.ok(html.indexOf('For every') < html.indexOf('Assume that'));
  assert.ok(html.indexOf('Assume that') < html.indexOf('Q(x)'));
  assert.equal(trace.filter(e => e.kind === 'scope' && e.path.includes('Logic.archived')).length, 0);
  assert.equal(trace.filter(e => e.kind === 'scope').length, 2,
    'The output consumer must not infer extra binders from TeX text');
});

test('binder identity, annotation text, conditions, inheritance, and source survive the plan', () => {
  const scope = declaration('Identity.two-x', {
    kind: 'scope', label: 'For every', assumptions: false,
    bindings: [binding('outer-x', 'x : X'), binding('inner-x', 'x : Y')],
    continuation: 'satisfying', compactBody: false, joinNextScope: false,
    body: {kind: 'group', role: 'sequence', label: 'the following hold', children: [
      leaf('0_{\\mathbb R} < x'), leaf('x < R'),
    ]},
  }, {source: {file: 'Identity.lean', startByte: 0, endByte: 15,
              text: 'theorem two_x :'}});
  const structure = declaration('Identity.record', leaf('X'), {kind: 'structure',
    fieldsLabel: 'Additional conditions',
    parents: [{name: 'Parent', type: {tex: 'Y'}, components: null,
               fields: [{id: 'Parent.a', name: 'a', doc: '', inlineCandidate: true,
                         body: leaf('a : X')}]}],
    fields: [{id: 'Identity.record.b', name: 'b', doc: '', inlineCandidate: true,
              body: leaf('b < R')}]});
  const {html, trace} = renderPlan(document([scope, structure]), {renderMath: textMath});
  assert.deepEqual(trace.find(e => e.kind === 'scope').binderIds, ['outer-x', 'inner-x']);
  assert.deepEqual(trace.filter(e => e.kind === 'field').map(e => e.id),
    ['Parent.a', 'Identity.record.b']);
  assert.ok(html.includes('0_{\\mathbb R} < x'));
  assert.ok(html.indexOf('Parent.a') < html.indexOf('Identity.record.b'));
  assert.ok(html.includes('theorem two_x :'));
  assert.ok(html.includes('Additional conditions'));
});

test('literal fallback stays escaped and scoped macros do not leak', () => {
  const fallback = declaration('Fallback.unknown', leaf('',
    '<img src=x onerror=alert(1)> & Ω\nunknown \\term'));
  const first = declaration('Macro.local', leaf('\\foo'),
    {htmlMacros: {'\\foo': 'A'}});
  const second = declaration('Macro.global', leaf('\\foo'));
  const observed = [];
  const plan = document([fallback, first, second]);
  plan.assets.htmlMacros = {'\\foo': 'B'};
  const {html, trace} = renderPlan(plan, {renderMath: (tex, _display, macros) => {
    if (tex === '\\foo') observed.push(macros['\\foo']);
    return textMath(tex);
  }});
  assert.deepEqual(observed, ['A', 'B']);
  assert.ok(html.includes('&lt;img src=x onerror=alert(1)&gt; &amp; Ω'));
  assert.ok(!html.includes('<img src=x'));
  assert.ok(html.includes('unknown \\term'));
  assert.equal(trace.filter(e => e.kind === 'formula' && e.leanFallback !== null).length, 1);
  plan.blocks[0].value.displayBody.expr.leanFallback = null;
  // Rebuild matching retained evidence and coverage after changing the canonical fixture.
  completeFixturePlan(plan);
  assert.equal(plan.blocks[0].value.logicalEvidence.body.formula.value.leanFallback, null);
  assert.throws(() => renderPlan(plan, {renderMath: textMath}), /unresolved mathematical presentation/);
});

test('authored prose distinguishes math, code and escaped delimiters', () => {
  const d = declaration('Prose.sample', leaf('x=x'), {
    doc: 'Bounds $\\lambda I\\preceq A(x)$ hold. Write `$x$` or \\$5. Then $$x=y$$.',
  });
  const rendered = [];
  const {html} = renderPlan(document([d]), {renderMath: (tex, display) => {
    rendered.push([tex, display]);
    return textMath(tex);
  }});
  assert.deepEqual(rendered.filter(([tex]) => tex.includes('lambda') || tex === 'x=y'),
    [['\\lambda I\\preceq A(x)', false], ['x=y', true]]);
  assert.ok(html.includes('<code>$x$</code>'));
  assert.ok(html.includes('\\$5'));
  assert.ok(html.indexOf('Bounds') < html.indexOf('x=x'));
});

test('document order and repeated inclusions use occurrence identity', () => {
  const one = declaration('Imported.Nat.add_comm', leaf('a+b=b+a'),
    {occurrenceKey: 'include/first'});
  const two = declaration('Imported.Nat.add_comm', leaf('a+b=b+a'),
    {occurrenceKey: 'include/second'});
  const blocks = [{kind: 'section', id: 'intro', title: 'Intro', level: 1,
    children: [{kind: 'paragraph', text: 'Before & after'},
      {kind: 'inclusion', id: 'first', children: [{kind: 'declaration', value: one}]},
      {kind: 'inclusion', id: 'second', children: [{kind: 'declaration', value: two}]}]}];
  const {html, trace} = renderPlan(document([one, two], blocks), {renderMath: textMath});
  assert.deepEqual(trace.filter(e => e.kind === 'declaration').map(e => e.occurrenceKey),
    ['include/first', 'include/second']);
  assert.ok(html.indexOf('Before &amp; after') < html.indexOf('decl-include/first'));
  assert.ok(html.indexOf('decl-include/first') < html.indexOf('decl-include/second'));
  assert.equal((html.match(/data-declaration-id="Imported.Nat.add_comm"/g) ?? []).length, 2);
});

test('structured reference IDs distinguish equal glyphs and reject injection', () => {
  const fragment = (id, owner) => [{kind: 'reference', target: {id, declaration: owner},
    children: [{kind: 'text', tex: 'x'}]}];
  const a = referenceTex(fragment('1_1', 'Local.x'));
  const b = referenceTex(fragment('2_2', 'Imported.x'));
  assert.equal(a.plain, b.plain);
  assert.deepEqual([...a.ids], ['1_1']);
  assert.deepEqual([...b.ids], ['2_2']);
  assert.notEqual(a.tex, b.tex);
  assert.throws(() => referenceTex(fragment('bad}', 'x')), /Invalid structured reference ID/);
});

test('live snapshot boundary rejects stale replies and keeps one active plus newest pending', async () => {
  const gate = new LivePlanClient();
  const input = async (version, extras = {}) => {
    const sourceText = `theorem t${version} : True := by trivial`;
    return {uri: 'file:///Migration.lean', session: 'open-1', version, sourceText,
      sourceHash: await sourceHash(sourceText), selectionKey: 'whole', profile: 'core',
      dependencyFingerprint: 'imports-v1', ...extras};
  };
  let release;
  const waiting = new Promise(resolve => {release = resolve;});
  let started;
  const began = new Promise(resolve => {started = resolve;});
  const published = [];
  const first = gate.request(await input(1), async snapshot => {
    started(); await waiting; return compilerResult(snapshot, {schema: 3, value: 1});
  }, result => published.push(result.plan.value));
  await began;
  const stale = gate.request(await input(2), snapshot => compilerResult(snapshot,
    {schema: 3, value: 2}), result => published.push(result.plan.value));
  const latest = gate.request(await input(3, {dependencyFingerprint: 'imports-v2'}),
    snapshot => compilerResult(snapshot, {schema: 3, value: 3}),
    result => published.push(result.plan.value));
  assert.deepEqual(gate.workload, {running: 1, pending: 1});
  assert.equal(await stale, false);
  release();
  assert.equal(await first, false);
  assert.equal(await latest, true);
  assert.deepEqual(published, [3]);
  await assert.rejects(gate.request(await input(2), snapshot => compilerResult(snapshot, {}),
    () => {}), StaleVersionError);
  const bad = await input(4);
  bad.sourceHash = 'forged';
  await assert.rejects(gate.request(bad, snapshot => compilerResult(snapshot, {}),
    () => assert.fail('forged input was published')), SnapshotMismatchError);
});

test('standalone HTML survives narrow and wide Chromium viewports', async () => {
  const dependency = process.env.LEANPRINT_LIVEVERSO_ROOT
    ?? '/home/jaume/Projects/Research/ChatGPT/LiveVerso';
  const katexModule = process.env.KATEX_MODULE
    ?? path.join(dependency, 'node_modules/katex/dist/katex.js');
  const katexCss = process.env.KATEX_CSS
    ?? path.join(dependency, 'node_modules/katex/dist/katex.min.css');
  const playwrightPath = process.env.PLAYWRIGHT_MODULE
    ?? path.join(dependency, 'node_modules/playwright');
  const {chromium} = require(playwrightPath);
  const browserLibRoot = process.env.LEANPRINT_BROWSER_LIB_ROOT
    ?? '/home/codex/.local/liveverso-system';
  const browserLibs = [path.join(browserLibRoot, 'usr/lib/x86_64-linux-gnu'),
    path.join(browserLibRoot, 'lib/x86_64-linux-gnu')];
  if (await Promise.all(browserLibs.map(dir => fs.stat(dir).then(() => true, () => false))).then(items => items.every(Boolean)))
    process.env.LD_LIBRARY_PATH = [...browserLibs, process.env.LD_LIBRARY_PATH].filter(Boolean).join(':');
  const d = declaration('Browser.sample', {
    kind: 'scope', label: 'For every', assumptions: false,
    bindings: [binding('n#1', 'n : \\mathbb N')], continuation: '',
    compactBody: false, joinNextScope: false,
    body: {kind: 'group', role: 'sequence', label: 'the following hold',
      children: [leaf('n \\leq n+1'), leaf('', '<img src=x onerror=alert(1)> & Ω')]},
  }, {doc: 'Description before source.', source: {file: 'Browser.lean',
    startByte: 0, endByte: 16, text: 'theorem sample :'}});
  const scratch = await fs.mkdtemp(path.join(os.tmpdir(), 'leanprint-web-corpus-'));
  let browser;
  try {
    const plan = path.join(scratch, 'plan.json');
    const output = path.join(scratch, 'page.html');
    await fs.writeFile(plan, JSON.stringify(document([d])));
    const {spawnSync} = await import('node:child_process');
    const result = spawnSync('node', [path.join(root, 'web/render-cli.ts'), plan, output], {
      env: {...process.env, KATEX_MODULE: katexModule, KATEX_CSS: katexCss}, encoding: 'utf8'});
    assert.equal(result.status, 0, result.stderr);
    browser = await chromium.launch({headless: true});
    const page = await browser.newPage();
    const errors = [];
    page.on('pageerror', error => errors.push(error.message));
    for (const width of [680, 1440]) {
      await page.setViewportSize({width, height: 900});
      await page.goto(`file://${output}`);
      assert.equal(await page.locator('.katex').count(), 2);
      assert.equal(await page.locator('img').count(), 0);
      assert.equal(await page.locator('script').count(), 0);
      assert.equal(await page.locator('.logic-scope').count(), 1);
      assert.equal(await page.locator('.logic-branch').count(), 2);
      assert.ok(await page.locator('.lean-fallback').textContent().then(text => text.includes('Ω')));
      const dimensions = await page.evaluate(() => ({width: innerWidth,
        scroll: document.documentElement.scrollWidth}));
      assert.ok(dimensions.scroll <= dimensions.width + 2, JSON.stringify(dimensions));
    }
    assert.deepEqual(errors, []);
    await page.close();
  } finally {
    await browser?.close();
    await fs.rm(scratch, {recursive: true, force: true});
  }
});
