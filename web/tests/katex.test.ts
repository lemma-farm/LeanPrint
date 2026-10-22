import test from 'node:test';
import assert from 'node:assert/strict';
import {createRequire} from 'node:module';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {katexRenderer} from '../katex.ts';
import {readKatexCss} from '../katex-notice.ts';
import {renderPlan} from '../render.ts';
import {completeFixturePlan} from './support/fixtures.ts';

const require = createRequire(import.meta.url);
const katex = require(process.env.KATEX_MODULE || 'katex');
const render = katexRenderer(katex);

test('KaTeX font embedding preserves CSS and fails on missing assets', () => {
  const scratch = fs.mkdtempSync(path.join(os.tmpdir(), 'leanprint-katex-css-'));
  try {
    fs.mkdirSync(path.join(scratch, 'fonts'));
    for (const extension of ['woff2', 'woff', 'ttf'])
      fs.writeFileSync(path.join(scratch, `fonts/test.${extension}`), Buffer.from([0, 1, 2]));
    const cssPath = path.join(scratch, 'katex.min.css');
    fs.writeFileSync(cssPath, `a{src:url(fonts/test.woff2)}\nb{src:url('fonts/test.woff')}\nc{src:url("fonts/test.ttf")}\nd{src:url(https://example.com/font.woff2)}`);
    assert.equal(readKatexCss(cssPath), 'a{src:url(data:font/woff2;base64,AAEC)}\nb{src:url(data:font/woff;base64,AAEC)}\nc{src:url(data:font/ttf;base64,AAEC)}\nd{src:url(https://example.com/font.woff2)}');
    fs.unlinkSync(path.join(scratch, 'fonts/test.woff2'));
    assert.throws(() => readKatexCss(cssPath), /ENOENT/);
    fs.writeFileSync(cssPath, 'a{src:url(fonts/unresolved file.woff2)}');
    assert.equal(readKatexCss(cssPath), 'a{src:url(fonts/unresolved file.woff2)}');
    assert.throws(() => readKatexCss(path.join(scratch, 'missing.css')), /ENOENT/);
  } finally { fs.rmSync(scratch, {recursive: true, force: true}); }
});

test('host fonts retain every face using only its WOFF2 URL', () => {
  const cssPath = path.join(path.dirname(require.resolve('katex')), 'katex.min.css');
  const source = fs.readFileSync(cssPath, 'utf8');
  const css = readKatexCss(cssPath, '-verso-data/katex/fonts/');
  assert.equal((css.match(/@font-face/g) || []).length, 20);
  assert.equal((css.match(/@font-face/g) || []).length, (source.match(/@font-face/g) || []).length);
  assert.equal((css.match(/url\("-verso-data\/katex\/fonts\/[^)]+\.woff2"\)/g) || []).length, 20);
  assert.doesNotMatch(css, /\.woff[)'" ]|\.ttf|data:font/);
  assert.match(css, /font-display:block/);
  assert.equal(css.slice(css.lastIndexOf('@font-face')).replace(/^@font-face\{[^}]*\}/, ''),
    source.slice(source.lastIndexOf('@font-face')).replace(/^@font-face\{[^}]*\}/, ''));
});

test('KaTeX omits only unsupported inner-environment positioning hints', () => {
  const cases = [
    String.raw`\begin{aligned}[t]&a=b\\&c=d\end{aligned}`,
    String.raw`\begin{gathered}[b]a\\b\end{gathered}`,
    String.raw`\begin{alignedat}[c]{1}a&=b\\c&=d\end{alignedat}`,
    String.raw`\begin{array}[t]{c}a\\b\end{array}`,
  ];
  for (const canonical of cases) {
    const html = render(canonical, true, {});
    assert.match(html, /katex-display/);
    assert.doesNotMatch(html, /\[[tbc]\]/);
    assert.ok(canonical.includes(']'), 'The canonical formula retains its LaTeX option');
  }
});

test('multiline extrema and typed navigation survive the browser projection', () => {
  const canonical = String.raw`\begin{aligned}[t]&\sup \htmlData{lean-ref=7,lean-frag=0}{f}\\[5pt]&\text{over }u\end{aligned}`;
  const html = render(canonical, true, {}, new Set(['7']), false, undefined,
    new Map([['0', '7']]));
  assert.doesNotMatch(html, /\[t\]/);
  assert.equal((html.match(/<mtr>/g) ?? []).length, 2);
  assert.match(html, /data-lean-ref="7"/);
  assert.match(html, /data-lean-frag="0"/);
  assert.match(html, /sup/);
  assert.match(html, /over/);
  assert.match(canonical, /\\begin\{aligned\}\[t\]/);
  const untrusted = render(canonical, true, {}, new Set(['other']), false,
    undefined, new Map([['0', '7']]));
  assert.doesNotMatch(untrusted, /data-lean-ref="7"/);
});

test('real bracketed mathematics and text remain bracketed', () => {
  const canonical = String.raw`\begin{aligned}[t]&x_{[t]}+\text{[t]}\\&[t]\end{aligned}`;
  const expected = String.raw`\begin{aligned}&x_{[t]}+\text{[t]}\\&[t]\end{aligned}`;
  assert.equal(render(canonical, true, {}), render(expected, true, {}));
  assert.match(render(canonical, true, {}), /\[t\]/);
  const unrelated = String.raw`\begin{aligned}[x]&z\end{aligned}`;
  assert.equal(render(unrelated, true, {}), katex.renderToString(unrelated, {
    displayMode: true, throwOnError: true, strict: 'ignore', maxExpand: 1000,
    maxSize: 25, macros: {}, trust: () => false,
  }));
});

test('canonical plans and formula traces keep the native alignment option', () => {
  const canonical = String.raw`\begin{aligned}[t]&\sup f\\&\text{over }u\end{aligned}`;
  const declaration = {
    id: 'Aligned.extremum', name: 'Aligned.extremum', kind: 'theorem',
    title: 'Aligned extremum', doc: '', leanType: '', hasSorry: false,
    htmlMacros: {}, signature: null,
    displayBody: {kind: 'formula', expr: {tex: canonical}},
  };
  const plan = completeFixturePlan({schema: 3, contractVersion: 1,
    title: 'Alignment', assets: {htmlMacros: {}},
    blocks: [{kind: 'declaration', value: declaration}], declarations: [declaration]});
  const before = JSON.stringify(plan);
  const result = renderPlan(plan, {renderMath: render});
  assert.equal(JSON.stringify(plan), before);
  assert.equal(result.trace.find(event => event.kind === 'formula')?.tex, canonical);
  assert.doesNotMatch(result.html, /\[t\]/);
});

test('registered LaTeX glyph wrappers render in KaTeX without changing canonical evidence', () => {
  const declaration = {id: 'Glyph.value', kind: 'definition', title: 'A glyph',
    displayBody: {kind: 'formula', expr: {tex: 'ū+x'}}};
  const plan = completeFixturePlan({schema: 3, contractVersion: 1, title: 'Glyph',
    assets: {htmlMacros: {}, glyphs: {'ū': String.raw`\ensuremath{\bar{u}}`}},
    blocks: [{kind: 'paragraph', text: 'Let $ū$ be fixed.'},
      {kind: 'declaration', value: declaration}], declarations: [declaration]});
  const before = JSON.stringify(plan);
  const result = renderPlan(plan, {renderMath: render});
  assert.match(result.html, /accent-body/);
  assert.doesNotMatch(result.html, /katex-error/);
  assert.equal(JSON.stringify(plan), before);
  assert.equal(result.trace.find(event => event.kind === 'formula')?.tex, 'ū+x');
  const mathematics = (html: string) => html.replace(/<annotation\b[^>]*>.*?<\/annotation>/g, '');
  assert.equal(mathematics(render(String.raw`x_\ensuremath{a+b}`, false, {})),
    mathematics(render(String.raw`x_{a+b}`, false, {})));
});
