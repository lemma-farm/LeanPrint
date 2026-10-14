import { test, expect, Page } from '@playwright/test';
import * as path from 'node:path';
import * as fs from 'node:fs/promises';
import { ParserBackend } from '../src/backend';
import { previewBlocks } from '../src/preview';
import { declarationHtml } from '../src/leanprintLayout';
import type { PreviewUpdate } from '../src/protocol';
let backend: ParserBackend;
test.beforeAll(() => { backend = new ParserBackend(path.resolve('backend/.lake/build/bin/liveverso-parser')); });
test.afterAll(() => backend.dispose());
test.beforeEach(async ({ page }) => {
  await page.addInitScript(() => {
    (window as any).messages = [];
    (window as any).acquireVsCodeApi = () => ({ postMessage: (m: any) => (window as any).messages.push(m), getState: () => undefined, setState: () => {} });
  });
  await page.goto('/tests/harness.html');
});
async function send(page: Page, source: string, version: number): Promise<PreviewUpdate> {
  const parsed = await backend.parse(source);
  const update: PreviewUpdate = { type: 'update', generation: version, version, title: 'Mathematical notebook', mode: 'Verso',
    blocks: previewBlocks(parsed, 0, 'fixture'), errors: parsed.errors, elapsedMs: parsed.elapsedMs, semanticKey: 'fixture' };
  await page.evaluate(u => window.postMessage(u, '*'), update);
  await page.waitForFunction(v => (window as any).messages.some((m: any) => m.type === 'painted' && m.version === v), version);
  return update;
}
test('renders math and exact Verso emphasis, recovers errors, and rejects script injection', async ({ page }) => {
  await send(page, '# A mathematical notebook\n\nA *bold* claim, _emphasis_, and $$`\\sum_{k=1}^n k = \\frac{n(n+1)}2`.\n\nSee {name}`Nat.add_zero`.\n', 1);
  await expect(page.locator('strong')).toHaveText('bold'); await expect(page.locator('.katex-display')).toBeVisible();
  await expect(page.locator('#status')).toHaveText('Live · semantics pending');
  await page.screenshot({ path: 'test-results/liveverso-preview.png', fullPage: true });
  await send(page, 'Good.\n\nUnfinished {role\n\nLast paragraph.', 2);
  await expect(page.locator('#errors')).not.toBeEmpty(); await expect(page.locator('#document')).toContainText('Last paragraph.');
  await page.evaluate(() => window.postMessage({ type: 'update', generation: 3, version: 3, title: 'Unsafe input', mode: 'Verso', errors: [], elapsedMs: 0,
    blocks: [{ id: 'unsafe', html: '<img src=x onerror="window.pwned=true"><script>window.pwned=true</script><a href="javascript:alert(1)">bad</a>', pending: [], sourceLine: 0 }] }, '*'));
  await expect(page.locator('#document script')).toHaveCount(0);
  expect(await page.evaluate(() => (window as any).pwned)).toBeUndefined();
  await expect(page.locator('#document a')).not.toHaveAttribute('href', /javascript/);
});
test('preserves scroll anchors and expanded notes while prose changes before slow code', async ({ page }) => {
  const source = Array.from({ length: 150 }, (_, i) => `Paragraph ${i} has mathematical prose and $\`x_${i}\`.`).join('\n\n') + '\n\nA note[^n].\n\n[^n]: Expanded content.\n\n```lean\n#eval IO.sleep 10000\n```';
  await send(page, source, 1);
  const note = page.locator('details'); await note.scrollIntoViewIfNeeded(); await note.locator('summary').click();
  const top = await note.evaluate(el => el.getBoundingClientRect().top);
  const originalId = await note.evaluate(el => el.parentElement!.parentElement!.id);
  await send(page, source.replace('Paragraph 0', 'Edited paragraph zero with some additional words'), 2);
  await expect(note).toHaveAttribute('open', '');
  expect(Math.abs((await note.evaluate(el => el.getBoundingClientRect().top)) - top)).toBeLessThan(3);
  expect(await note.evaluate(el => el.parentElement!.parentElement!.id)).toBe(originalId);
  await expect(page.locator('pre')).toContainText('IO.sleep 10000');
  const stale = await backend.parse('STALE RESULT');
  await page.evaluate(data => window.postMessage(data, '*'), { type: 'update', generation: 1, version: 1, blocks: previewBlocks(stale, 0, 'stale'), errors: [], title: 'stale', mode: 'Verso', elapsedMs: 0 });
  await expect(page.locator('#document')).not.toContainText('STALE RESULT');
});
test('source navigation and full-render controls send bounded messages', async ({ page }) => {
  await send(page, '# Title\n\nClick this paragraph.', 1);
  await page.locator('#document p').dblclick();
  expect(await page.evaluate(() => (window as any).messages.find((m: any) => m.type === 'reveal').line)).toBe(2);
  await page.locator('#full-render').click();
  expect(await page.evaluate(() => (window as any).messages.some((m: any) => m.type === 'fullRender'))).toBe(true);
});
test('long-document browser patch benchmark', async ({ page }) => {
  const source = Array.from({ length: 600 }, (_, i) => `Paragraph ${i}. A *precise* statement with _emphasis_ and $\`x_${i} + 0 = x_${i}\`.`).join('\n\n') + '\n\n```lean\n#eval IO.sleep 10000\n```';
  await send(page, source, 1);
  const times: number[] = [];
  for (let v = 2; v < 22; v++) {
    const started = performance.now();
    await send(page, source.replace('Paragraph 0.', `Edited paragraph zero ${v}.`), v);
    times.push(performance.now() - started);
  }
  times.sort((a, b) => a - b);
  const patches = await page.evaluate(() => (window as any).messages.filter((m: any) => m.type === 'painted' && m.version > 1).map((m: any) => m.renderMs).sort((a: number, b: number) => a - b));
  const report = { paragraphs: 600, samples: times.length, bytes: Buffer.byteLength(source),
    parseAndBrowserP50Ms: times[Math.floor(times.length * .5)], parseAndBrowserP95Ms: times[Math.floor(times.length * .95)],
    domPatchP95Ms: patches[Math.floor(patches.length * .95)] };
  await fs.writeFile('test-results/browser-benchmark.json', JSON.stringify(report, null, 2));
  console.log(report);
  expect(report.parseAndBrowserP95Ms).toBeLessThan(500); // CI regression guard; the product target is 100–200 ms including debounce.
});

test('LeanTeX switching retains math DOM and rejects obsolete semantic patches', async ({ page }) => {
  await send(page, 'A live mathematical statement.', 1);
  await page.selectOption('#profile', 'leantex');
  const semantic = { type: 'semantic', version: 1, key: 'fixture', state: 'checked', message: 'Elaborated statement', elapsedMs: 37, html: '<code class="math display">x^2 + y^2</code>' };
  await page.evaluate(data => window.postMessage(data, '*'), semantic);
  await expect(page.locator('#semantic-content .katex')).toBeVisible();
  await expect(page.locator('#semantic-status')).toHaveText('Elaborated statement');
  await expect(page.locator('#timing')).toContainText('Preview ·');
  await page.evaluate(() => { (window as any).savedMath = document.querySelector('#semantic-content .katex'); });
  await page.selectOption('#profile', 'verso');
  await expect(page.locator('#semantic-pane')).toBeHidden();
  await expect(page.locator('#timing')).toContainText('Prose');
  await page.selectOption('#profile', 'leantex');
  expect(await page.evaluate(() => (window as any).savedMath === document.querySelector('#semantic-content .katex'))).toBe(true);
  await send(page, 'Edited prose is immediate.', 2);
  await expect(page.locator('#semantic-status')).toContainText('stale');
  await page.evaluate(data => window.postMessage(data, '*'), { ...semantic, html: '<p>OBSOLETE</p>' });
  await expect(page.locator('#semantic-content')).not.toContainText('OBSOLETE');
  await page.evaluate(data => window.postMessage(data, '*'), { ...semantic, version: 2, html: '<code class="math display">x^3</code>' });
  await expect(page.locator('#semantic-pane')).toHaveAttribute('data-state', 'checked');
  await expect(page.locator('#semantic-content .katex-error')).toHaveCount(0);
  const next = await send(page, 'Another declaration.', 3);
  await page.evaluate(data => window.postMessage(data, '*'), { ...next, generation: 4, semanticKey: 'another-file' });
  await expect(page.locator('#semantic-content')).toBeEmpty();
});

test('long semantic equations wrap at KaTeX break points without changing their TeX', async ({ page }) => {
  await page.setViewportSize({ width: 680, height: 900 });
  await send(page, 'A long equation.', 1);
  await page.selectOption('#profile', 'leantex');
  const tex = Array.from({ length: 30 }, (_, i) => `a_{${i}}`).join(' + ') + ' = 0';
  await page.evaluate(tex => window.postMessage({ type: 'semantic', version: 1, key: 'fixture', state: 'checked', message: 'Checked',
    html: `<section class="leanprint-declaration"><div class="formula"><code class="math display">${tex}</code></div></section>` }, '*'), tex);
  const display = page.locator('#semantic-content .katex-display');
  await expect(display).toBeVisible();
  await expect(display.locator('annotation')).toHaveText(tex);
  const bounds = await display.evaluate(el => ({ width: el.clientWidth, scrollWidth: el.scrollWidth,
    rows: new Set([...el.querySelectorAll('.katex-html > .katex-base')].map(n => Math.round(n.getBoundingClientRect().top))).size }));
  expect(bounds.rows).toBeGreaterThan(1);
  expect(bounds.scrollWidth).toBeLessThanOrEqual(bounds.width + 2);
});

test('structure fields share a line when they fit and reflow without changing mathematics', async ({ page }) => {
  await page.setViewportSize({ width: 900, height: 900 });
  await send(page, 'A structure with fields of different lengths.', 1);
  await page.selectOption('#profile', 'leantex');
  const atom = (tex: string) => ({ kind: 'const', tex });
  const { html, formulas } = declarationHtml({ name: 'Example', title: 'Example', kind: 'structure',
    doc: '', leanType: '', hasSorry: false, type: atom(''), lhs: 'E', parameters: [], fields: [
      { name: 'isOpen', isProp: true, type: atom('\\Omega\\text{ is open}') },
      { name: 'velocityAlongTrajectory', bindingTex: 'u : \\mathbb R^d \\to \\mathbb R^d', type: atom('') },
      { name: 'equation', isProp: true, type: { kind: 'forall', nameTex: 'x', type: atom('X'), tex: '', body: atom('P(x)') } },
      { name: 'documented', doc: 'A useful field. $x^2$', isProp: true, type: atom('Q') },
    ] });
  await page.evaluate(html => window.postMessage({ type: 'semantic', version: 1, key: 'fixture', state: 'checked', message: 'Checked', html }, '*'), html);
  const fields = page.locator('.structure-field');
  await expect(fields).toHaveCount(4);
  const bounds = (index: number) => fields.nth(index).evaluate(el => ({
    name: el.querySelector('h3')!.getBoundingClientRect().toJSON(),
    body: el.querySelector('.field-body')!.getBoundingClientRect().toJSON(),
  }));
  for (const i of [0, 1]) {
    const b = await bounds(i);
    expect(b.body.x).toBeGreaterThan(b.name.right);
    expect(Math.abs(b.body.y - b.name.y)).toBeLessThan(10);
  }
  expect((await bounds(2)).body.y).toBeGreaterThanOrEqual((await bounds(2)).name.bottom);
  await expect(fields.nth(3).locator('h3')).toHaveText('documented');
  await expect(fields.nth(3)).toContainText('A useful field.');
  await expect(fields.nth(3).locator('.field-doc .katex')).toHaveCount(1);
  await page.setViewportSize({ width: 320, height: 900 });
  await expect.poll(async () => (await bounds(1)).body.y - (await bounds(1)).name.bottom).toBeGreaterThanOrEqual(0);
  const narrow = await bounds(1);
  expect(Math.abs(narrow.body.x - narrow.name.x)).toBeLessThan(2);
  expect(await page.locator('#semantic-content annotation').evaluateAll(nodes => nodes.filter(n => !n.closest('.field-doc')).map(n => n.textContent))).toEqual(formulas);
  expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBeLessThanOrEqual(320);
  await page.setViewportSize({ width: 900, height: 900 });
  await expect.poll(async () => (await bounds(1)).body.x - (await bounds(1)).name.right).toBeGreaterThan(0);
});


test('LaTeX ensuremath annotations render inside field formulas and notation previews', async ({ page }) => {
  await send(page, 'Square-integrable weak spatial gradient.', 1);
  await page.selectOption('#profile', 'leantex');
  const formula = String.raw`\ensuremath{D_xu_{\mathit{data}}} \in L^2(U \times J;\mu_{\operatorname{SpaceTime}_d})`;
  const { html } = declarationHtml({ name: 'gradient', title: 'Gradient', kind: 'notation',
    doc: '', leanType: '', hasSorry: false, type: { kind: 'const', tex: '' }, writtenAs: formula,
    source: 'local notation "gradient(" data ")" => Data.gradient data' });
  await page.evaluate(html => window.postMessage({ type: 'semantic', version: 1, key: 'fixture', state: 'checked', message: 'Checked', html }, '*'), html);
  await expect(page.locator('#semantic-content .katex')).toBeVisible();
  await expect(page.locator('#semantic-content .katex-error')).toHaveCount(0);
  await expect(page.locator('#semantic-content .katex-html')).not.toContainText('ensuremath');
  await expect(page.locator('#semantic-content [style*="color:#cc0000"]')).toHaveCount(0);
  await expect(page.locator('.notation-source')).toContainText('Data.gradient data');
  await expect(page.locator('annotation')).toHaveText(formula);
});


test('Lean fallback is readable monospace and keeps surrounding mathematics', async ({ page }) => {
  await send(page, 'Mixed mathematical and Lean presentation.', 1);
  await page.selectOption('#profile', 'leantex');
  const tex = String.raw`x^2 + \LeanCode{AEStronglyMeasurable data.u volume; \char8721{} i, f i}`;
  await page.evaluate(tex => window.postMessage({ type: 'semantic', version: 1, key: 'fixture',
    state: 'checked', message: 'Checked', html: '<code class="math display">' + tex + '</code>' }, '*'), tex);
  await expect(page.locator('#semantic-content .katex')).toBeVisible();
  await expect(page.locator('#semantic-content .katex-error')).toHaveCount(0);
  await expect(page.locator('#semantic-content .katex-html .texttt').first()).toContainText('AEStronglyMeasurable');
  await expect(page.locator('#semantic-content .katex-html')).toContainText('data.u volume');
  await expect(page.locator('#semantic-content .katex-html')).not.toContainText('LeanCode');
  await expect(page.locator('#semantic-content .katex-html')).toContainText('∑');
  await expect(page.locator('#semantic-content annotation')).toHaveText(tex);
});


test('whole Lean fallbacks preserve literal source and wrap at narrow widths', async ({ page }) => {
  await page.setViewportSize({ width: 360, height: 800 });
  await send(page, 'An unsupported expression remains readable Lean.', 1);
  await page.selectOption('#profile', 'leantex');
  const source = 'Tendsto (fun s => someLongNamespace.someLongOperation (fun x => data.u (x, s) - data.u (x, t)))\n  (𝓝 t) (𝓝 0) -- <img src=x>';
  const { html } = declarationHtml({ name: 'Example', title: 'Example', kind: 'structure', doc: '',
    leanType: '', hasSorry: false, type: { kind: 'const', tex: '' }, lhs: 'E', parameters: [],
    fields: [{ name: 'condition', isProp: true, type: { kind: 'app', tex: '\\LeanCode{Tendsto}', leanSource: source } }] });
  await page.evaluate(html => window.postMessage({ type: 'semantic', version: 1, key: 'fixture',
    state: 'checked', message: 'Checked', html }, '*'), html);
  const code = page.locator('.lean-fallback');
  await expect(code).toHaveText(source);
  await expect(page.locator('#semantic-content img')).toHaveCount(0);
  const bounds = await code.evaluate(el => ({ height: el.getBoundingClientRect().height,
    width: el.clientWidth, scrollWidth: el.scrollWidth }));
  expect(bounds.height).toBeGreaterThan(40);
  expect(bounds.scrollWidth).toBeLessThanOrEqual(bounds.width + 2);
  expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBeLessThanOrEqual(360);
});

test('short quantifiers share a line; wrapped and nested bodies have scope guides', async ({ page }) => {
  await page.setViewportSize({ width: 1000, height: 1000 });
  await send(page, 'Logical scopes', 1); await page.selectOption('#profile', 'leantex');
  const atom = (tex: string) => ({ kind: 'const', tex });
  const quant = (body: any) => ({ kind: 'forall', nameTex: 't', bindingTex: 't \\in \\mathbb R', type: atom('\\mathbb R'), body, tex: '' });
  const d: any = { name: 'Scopes', title: 'Scopes', kind: 'structure', leanType: '', type: atom(''), lhs: 'S', parameters: [], fields: [
    { name: 'short', isProp: true, type: quant(atom('u_{\\mathit{data}}(\\cdot,t) \\in L^2(\\mathbb R)')) },
    { name: 'long', isProp: true, type: quant(atom('\\lim_{s\\to t} \\|u(s)-u(t)\\| + \\|v(s)-v(t)\\| + \\|w(s)-w(t)\\| = 0')) },
    { name: 'nested', isProp: true, type: quant({ layout: 'binder', label: 'There exist', args: [{ explicit: true,
      expr: { kind: 'lambda', nameTex: 'x', type: atom('X'), body: atom('P(t,x)') } }], tex: '' }) },
  ] };
  const { html, formulas } = declarationHtml(d);
  await page.evaluate(html => window.postMessage({ type: 'semantic', version: 1, key: 'fixture', state: 'checked', message: 'Checked', html }, '*'), html);
  const first = page.locator('.structure-field').nth(0).locator('.logic-scope');
  await expect(first).toHaveClass(/scope-inline/);
  const nested = page.locator('.structure-field').nth(2).locator('.logic-scope').first();
  await expect(nested).not.toHaveClass(/scope-inline/);
  expect(await nested.locator(':scope > .logic-body').evaluate(el => getComputedStyle(el).borderLeftWidth)).toBe('2px');
  await page.setViewportSize({ width: 320, height: 1000 });
  await expect(first).not.toHaveClass(/scope-inline/);
  expect(await first.locator(':scope > .logic-body').evaluate(el => getComputedStyle(el).borderLeftWidth)).toBe('2px');
  expect(await page.locator('#semantic-content annotation').evaluateAll(nodes => nodes.filter(n => !n.closest('.field-doc')).map(n => n.textContent))).toEqual(formulas);
  await page.setViewportSize({ width: 1000, height: 1000 });
  await expect(first).toHaveClass(/scope-inline/);
  // An unchanged result (or a later arriving document section) must not
  // repeatedly clone and force layout of already measured quantifiers.
  await page.evaluate(async () => {
    await document.fonts.ready;
    await new Promise(resolve => requestAnimationFrame(() => requestAnimationFrame(resolve)));
    (window as any).measurements = 0;
    const clone = Element.prototype.cloneNode;
    Element.prototype.cloneNode = function(deep?: boolean) {
      if (this.matches('.logic-binders, .katex')) ++(window as any).measurements;
      return clone.call(this, deep);
    };
  });
  await page.evaluate(html => window.postMessage({ type: 'semantic', version: 1, key: 'fixture', state: 'checked', message: 'Checked again', html }, '*'), html);
  await expect(page.locator('#semantic-status')).toHaveText('Checked again');
  expect(await page.evaluate(() => (window as any).measurements)).toBe(0);
});

test('semantic references support safe hover, click and keyboard navigation, and reject stale data', async ({ page }) => {
  await send(page, 'Navigation', 1); await page.selectOption('#profile', 'leantex');
  const html = String.raw`<div><code class="math">\htmlData{lean-ref=1}{\mathcal E}(x) + \htmlData{lean-ref=2}{\sqrt{x}} + \htmlData{lean-ref=999}{z} + \href{javascript:alert(1)}{bad}</code></div>`;
  await page.evaluate(html => window.postMessage({ type: 'semantic', key: 'fixture', version: 1, state: 'checked', message: 'Checked', html,
    references: [{ id: '1', name: 'Example.energy' }, { id: '2', name: 'Real.sqrt' }] }, '*'), html);
  const link = page.locator('#semantic-content [data-lean-ref="1"]');
  await expect(link).toHaveAttribute('role', 'link');
  await expect(page.locator('#semantic-content [data-lean-ref="999"]')).toHaveCount(0);
  await expect(page.locator('#semantic-content a')).toHaveCount(0);
  await link.hover();
  await expect.poll(() => page.evaluate(() => (window as any).messages.some((m: any) => m.type === 'leanReference' && m.id === '1' && m.action === 'hover'))).toBe(true);
  const details = { name: 'Example.energy', signature: 'ℝ → ℝ', doc: '<img src=x onerror=alert(1)> Literal documentation', uri: 'file:///fixture.lean', range: { start: { line: 1, character: 0 }, end: { line: 1, character: 6 } } };
  await page.evaluate(details => window.postMessage({ type: 'referenceDetails', key: 'fixture', version: 1, id: '1', details }, '*'), details);
  await expect(page.locator('.reference-popup')).toContainText('Literal documentation');
  await expect(page.locator('.reference-popup img')).toHaveCount(0);
  await link.click();
  await expect.poll(() => page.evaluate(() => (window as any).messages.some((m: any) => m.type === 'leanReference' && m.id === '1' && m.action === 'open'))).toBe(true);
  await link.focus(); await page.keyboard.press('Enter');
  await page.keyboard.press('Escape'); await expect(page.locator('.reference-popup')).toBeHidden();
  await send(page, 'Newer edit', 2);
  await page.evaluate(details => window.postMessage({ type: 'referenceDetails', key: 'fixture', version: 1, id: '1', details }, '*'), details);
  await expect(page.locator('.reference-popup')).toBeHidden();
});

test('preview timing includes slow semantics and clears on edits and refresh', async ({ page }) => {
  await send(page, 'Fast prose, slow mathematics', 1);
  await page.selectOption('#profile', 'leantex');
  await expect(page.locator('#timing')).toHaveText('Preview · checking…');
  await page.evaluate(() => window.postMessage({ type: 'semantic', key: 'fixture', version: 1,
    state: 'checked', message: 'Checked', elapsedMs: 2400, html: '<code class="math">x^2</code>' }, '*'));
  await expect(page.locator('#timing')).toHaveText(/Preview · 2\.\d+ s/);
  await page.selectOption('#profile', 'verso');
  await expect(page.locator('#timing')).toHaveText(/Prose · .*ms/);
  await page.selectOption('#profile', 'leantex');
  await expect(page.locator('#timing')).toHaveText(/Preview · 2\.\d+ s/);
  await page.evaluate(() => window.postMessage({ type: 'semantic', key: 'fixture', version: 1,
    state: 'pending', message: 'Checking full file…' }, '*'));
  await expect(page.locator('#timing')).toHaveText('Preview · checking…');
  await send(page, 'New edit', 2);
  await page.evaluate(() => window.postMessage({ type: 'semantic', key: 'fixture', version: 1,
    state: 'checked', message: 'Old result', elapsedMs: 2400 }, '*'));
  await expect(page.locator('#timing')).toHaveText('Preview · checking…');
});

test('whole document interleaves prose and mathematics, rejects stale updates and keeps sections scrollable', async ({ page }) => {
  await page.evaluate(() => {
    window.postMessage({ type: 'scope', scope: 'document' }, '*');
    window.postMessage({ type: 'profile', profile: 'leantex' }, '*');
    window.postMessage({ type: 'documentStart', generation: 1, version: 1, uri: 'file:///book.lean', title: 'book.lean · Whole document',
      sections: [{ key: 'intro', sourceLine: 0, declaration: false }, ...Array.from({length: 15}, (_, i) => ({ key: `d${i}`, sourceLine: i + 2, declaration: true }))] }, '*');
    window.postMessage({ type: 'documentProse', generation: 1, key: 'intro', blocks: [{ html: '<h1>A whole book</h1>', pending: [] }], errors: [] }, '*');
    for (let i = 0; i < 15; i++) {
      window.postMessage({ type: 'documentProse', generation: 1, key: `d${i}`, blocks: [{ html: `<p>Documentation ${i}</p>`, pending: [] }], errors: [] }, '*');
      window.postMessage({ type: 'documentSemantic', generation: 1, update: { type: 'semantic', key: `d${i}`, version: 1, state: 'checked', message: 'Checked', html: `<h2>Definition ${i}</h2><code class="math">x^${i}</code><details><summary>Lean type</summary>body</details>` } }, '*');
    }
    window.postMessage({ type: 'documentDone', generation: 1, elapsedMs: 2100, errors: 0 }, '*');
  });
  await expect(page.locator('#whole-document .katex')).toHaveCount(15);
  await expect(page.locator('#status')).toHaveText('Document · live');
  await expect(page.locator('#document')).toBeHidden();
  await expect(page.locator('#semantic-pane')).toBeHidden();
  const last = page.locator('.document-section').last();
  await last.scrollIntoViewIfNeeded();
  await expect(last).toContainText('Definition 14');
  expect(await page.evaluate(() => window.scrollY)).toBeGreaterThan(1000);
  await last.locator('summary').click();
  await page.evaluate(() => {
    window.postMessage({ type: 'documentSemantic', generation: 0, update: { key: 'd14', version: 1, state: 'checked', html: 'STALE' } }, '*');
  });
  await expect(last).not.toContainText('STALE');
  await expect(last.locator('details')).toHaveAttribute('open', '');
  await page.locator('#profile').selectOption('verso');
  await expect(last.locator('.section-math')).toBeHidden();
  await expect(last.locator('.section-prose')).toBeVisible();
  await page.locator('#profile').selectOption('leantex');
  await expect(last.locator('details')).toHaveAttribute('open', '');
  await page.screenshot({ path: 'test-results/whole-document.png' });
});

test('local math variables block enclosing references and hover highlights only the pointed symbol', async ({ page }) => {
  await send(page, 'A product', 1);
  await page.evaluate(() => {
    window.postMessage({ type: 'profile', profile: 'leantex' }, '*');
    window.postMessage({ type: 'semantic', version: 1, key: 'fixture', state: 'checked', message: 'Checked',
      references: [{ id: '1', name: 'HMul.hMul' }, { id: '2', name: 'Q' }],
      html: String.raw`<code class="math">\htmlData{lean-ref=1}{\htmlData{lean-ref=2}{Q}(\htmlData{lean-ref=0}{c})\cdot\htmlData{lean-ref=0}{t}}</code>` }, '*');
  });
  const local = page.locator('[data-lean-ref="0"]').first();
  await local.hover(); await page.waitForTimeout(230);
  await expect(page.locator('.reference-popup')).toBeHidden();
  await expect(page.locator('.lean-ref-hover')).toHaveCount(0);
  await local.click();
  expect(await page.evaluate(() => (window as any).messages.filter((m: any) => m.type === 'leanReference'))).toHaveLength(0);
  const operator = page.locator('#semantic-content .mbin');
  await operator.hover();
  await expect(operator).toHaveClass(/lean-ref-hover/);
  await expect(page.locator('[data-lean-ref="1"]')).not.toHaveClass(/lean-ref-hover/);
  expect(await page.evaluate(() => (window as any).messages.filter((m: any) => m.type === 'leanReference').at(-1).id)).toBe('1');
  await local.hover(); await expect(page.locator('.reference-popup')).toBeHidden();
  await page.locator('[data-lean-ref="2"]').hover();
  await expect(page.locator('.reference-popup')).toBeVisible();
  expect(await page.evaluate(() => (window as any).messages.filter((m: any) => m.type === 'leanReference').at(-1).id)).toBe('2');
});

test('declaration descriptions follow their titles in both views and survive renderer switches', async ({ page }) => {
  await send(page, 'Description below the title.', 1);
  const html = '<section class="leanprint-declaration"><div class="declaration-heading"><h2>A declaration</h2></div><div class="formula"><code class="math">x=0</code></div></section>';
  await page.evaluate(html => {
    window.postMessage({ type: 'profile', profile: 'leantex' }, '*');
    window.postMessage({ type: 'semantic', key: 'fixture', version: 1, state: 'checked', html, message: 'Checked' }, '*');
  }, html);
  await expect(page.locator('.declaration-heading + #document')).toContainText('Description below the title.');
  await page.locator('#profile').selectOption('verso');
  await expect(page.locator('main > #document')).toBeVisible();
  await page.locator('#profile').selectOption('leantex');
  await expect(page.locator('.declaration-heading + #document')).toBeVisible();
  await page.evaluate(html => {
    window.postMessage({ type: 'scope', scope: 'document' }, '*');
    window.postMessage({ type: 'documentStart', uri: 'file:///book', title: 'book', version: 1, generation: 1, sections: [{key:'d',sourceLine:0,declaration:true}] }, '*');
    window.postMessage({ type: 'documentProse', generation: 1, key: 'd', blocks: [{html:'<p>A whole-document description.</p>',pending:[]}], errors: [] }, '*');
    window.postMessage({ type: 'documentSemantic', generation: 1, update: {type:'semantic',key:'d',version:1,state:'checked',html,message:'Checked'} }, '*');
  }, html);
  await expect(page.locator('#whole-document .declaration-heading + .section-prose')).toContainText('A whole-document description.');
  await page.locator('#profile').selectOption('verso');
  await expect(page.locator('#whole-document .document-section > .section-prose')).toBeVisible();
  await page.locator('#profile').selectOption('leantex');
  await expect(page.locator('#whole-document .declaration-heading + .section-prose')).toBeVisible();
});

test('whole document removes nested field sections and ignores stale removal', async ({ page }) => {
  await page.evaluate(() => {
    window.postMessage({type: 'scope', scope: 'document'}, '*');
    window.postMessage({type: 'profile', profile: 'leantex'}, '*');
    window.postMessage({type: 'documentStart', generation: 4, version: 1, uri: 'file:///S.lean', title: 'S',
      sections: ['parent', 'field1', 'field2', 'next'].map((key, sourceLine) => ({key, sourceLine, declaration: true}))}, '*');
    window.postMessage({type: 'documentRemove', generation: 3, keys: ['next']}, '*');
    window.postMessage({type: 'documentRemove', generation: 4, keys: ['field1', 'field2']}, '*');
    window.postMessage({type: 'documentSemantic', generation: 4, update: {key: 'field1', version: 1, state: 'checked', html: 'Duplicate'}}, '*');
    window.postMessage({type: 'documentDone', generation: 4, elapsedMs: 100, errors: 0}, '*');
  });
  await expect(page.locator('.document-section')).toHaveCount(2);
  await expect(page.locator('.document-section[data-key="next"]')).toHaveCount(1);
  await expect(page.locator('#whole-document')).not.toContainText('Duplicate');
});

test('shared declaration macros reach KaTeX without leaking to other declarations', async ({ page }) => {
  await send(page, 'Shared mathematical presentation.', 1);
  const make = (name: string, macros: Record<string, string>) => declarationHtml({ name, title: name,
    kind: 'theorem', leanType: '', htmlMacros: macros,
    type: { kind: 'const', tex: '\\SharedAverage_{i=1}^{n} x_i' } } as any).html;
  const html = make('Average', { '\\SharedAverage': '\\mathop{\\overline{\\sum}}' }) + make('Unregistered', {});
  await page.evaluate(html => window.postMessage({ type: 'semantic', version: 1, key: 'fixture', state: 'checked', message: 'Checked', html }, '*'), html);
  await page.locator('#profile').selectOption('leantex');
  const declarations = page.locator('.leanprint-declaration');
  await expect(declarations.nth(0).locator('.katex')).toHaveCount(1);
  await expect(declarations.nth(0).locator('.katex-html')).not.toContainText('SharedAverage');
  // Unknown commands remain visibly unsupported, proving the previous definition did not leak.
  await expect(declarations.nth(1).locator('.katex-html')).toContainText('SharedAverage');
});
