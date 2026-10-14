/** `node web/render-cli.ts PLAN.json OUTPUT.html [TRACE.json]` (Node 24+). */
import fs from 'node:fs';
import path from 'node:path';
import {createRequire} from 'node:module';
import {renderPlan} from './render.ts';
import {katexRenderer} from './katex.ts';
import {readKatexNotice, katexHtmlComment} from './katex-notice.ts';

const [input, output, explicitTrace] = process.argv.slice(2);
if (!input || !output) throw new Error('usage: node web/render-cli.ts PLAN.json OUTPUT.html [TRACE.json]');

const require = createRequire(import.meta.url);
let modulePath: string;
let katex: any;
let cssPath: string;
try {
  modulePath = process.env.KATEX_MODULE || require.resolve('katex');
  katex = require(modulePath);
  cssPath = process.env.KATEX_CSS || path.join(path.dirname(modulePath), 'katex.min.css');
} catch {
  process.stderr.write('KaTeX is unavailable. Run `npm install --prefix web` or set KATEX_MODULE to an installed katex.js file.\n');
  process.exit(2);
}
let css: string;
try {
  css = fs.readFileSync(cssPath, 'utf8').replace(/url\((?:['"]?)(fonts\/[^)'" ]+)(?:['"]?)\)/g,
  (_all: string, relative: string) => {
    const bytes = fs.readFileSync(path.join(path.dirname(cssPath), relative));
    const mime = relative.endsWith('.woff2') ? 'font/woff2'
      : relative.endsWith('.woff') ? 'font/woff' : 'font/ttf';
    return `url(data:${mime};base64,${bytes.toString('base64')})`;
  });
} catch {
  process.stderr.write('KaTeX stylesheet or fonts are unavailable. Set KATEX_CSS to the matching installed katex.min.css.\n');
  process.exit(2);
}
if (/url\((?:['"]?)fonts\//.test(css)) throw new Error('KaTeX fonts were not fully embedded');
let licenseComment: string;
try { licenseComment = katexHtmlComment(readKatexNotice(modulePath)); }
catch (error) {
  process.stderr.write(`KaTeX license notice is unavailable: ${String(error)}\n`);
  process.exit(2);
}

const plan = JSON.parse(fs.readFileSync(input, 'utf8'));
const interactiveReferences = process.env.LEANPRINT_INTERACTIVE_REFERENCES === '1';
const {html, trace} = renderPlan(plan, {
  css,
  interactiveReferences,
  renderMath: katexRenderer(katex),
});
fs.mkdirSync(path.dirname(output), {recursive: true});
if (!html.startsWith('<!doctype html>')) throw new Error('Standalone HTML is missing its doctype');
fs.writeFileSync(output, html.replace('<!doctype html>', `<!doctype html>\n${licenseComment}`));
const tracePath = explicitTrace || `${output}.trace.json`;
fs.mkdirSync(path.dirname(tracePath), {recursive: true});
fs.writeFileSync(tracePath, JSON.stringify(trace, null, 2) + '\n');
