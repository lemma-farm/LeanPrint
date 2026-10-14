/** Bundle the opt-in browser mount with its explicit KaTeX dependency.
 * Use an installed dependency tree via ESBUILD_MODULE/KATEX_MODULE if needed.
 */
import fs from 'node:fs';
import path from 'node:path';
import {createRequire} from 'node:module';
import {fileURLToPath} from 'node:url';
import {readKatexNotice, katexJsBanner} from '../web/katex-notice.ts';

const projectRoot = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const webRoot = path.join(projectRoot, 'web');
const requireFromWeb = createRequire(path.join(webRoot, 'package.json'));
let esbuild;
let katexModule;
try {
  esbuild = requireFromWeb(process.env.ESBUILD_MODULE || 'esbuild');
  katexModule = process.env.KATEX_MODULE || requireFromWeb.resolve('katex');
} catch {
  process.stderr.write('Browser runtime build requires installed esbuild and KaTeX. Run `npm install --prefix web` or set ESBUILD_MODULE and KATEX_MODULE.\n');
  process.exit(2);
}
const cssPath = process.env.KATEX_CSS || path.join(path.dirname(katexModule), 'katex.min.css');
let licenseBanner;
try { licenseBanner = katexJsBanner(readKatexNotice(katexModule)); }
catch (error) {
  process.stderr.write(`KaTeX license notice is unavailable: ${error.message}\n`);
  process.exit(2);
}
let css;
try {
  css = fs.readFileSync(cssPath, 'utf8').replace(/url\((?:['"]?)(fonts\/[^)'" ]+)(?:['"]?)\)/g,
    (_all, relative) => {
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

const output = path.resolve(process.argv[2] || path.join(webRoot, 'dist/leanprint-runtime.js'));
fs.mkdirSync(path.dirname(output), {recursive: true});
await esbuild.build({entryPoints: [path.join(webRoot, 'mount.ts')], outfile: output,
  bundle: true, platform: 'browser', format: 'iife', globalName: 'LeanPrintRuntime',
  target: ['es2020'], minify: true, alias: {katex: katexModule},
  banner: {js: licenseBanner}, legalComments: 'inline',
  define: {__LEANPRINT_KATEX_CSS__: JSON.stringify(css)}});
process.stdout.write(`${output} ${fs.statSync(output).size} bytes\n`);

// Importable browser package for hosts with their own application bundle.
// The pure entry does not import KaTeX, the mount, or either live adapter.
// Preserve the existing one-file IIFE for Verso's asset registration API.
if (!process.argv[2]) {
  await esbuild.build({entryPoints: {
    index: path.join(webRoot, 'index.ts'),
    mount: path.join(webRoot, 'mount.ts'),
    navigation: path.join(webRoot, 'navigation.ts'),
  }, outdir: path.join(webRoot, 'dist'), bundle: true, splitting: true,
    platform: 'browser', format: 'esm', target: ['es2020'], alias: {katex: katexModule},
    banner: {js: licenseBanner}, legalComments: 'inline',
    define: {__LEANPRINT_KATEX_CSS__: JSON.stringify(css)}});
}
