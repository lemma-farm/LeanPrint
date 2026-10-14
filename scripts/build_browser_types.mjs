/** Emit the browser package's public declarations with the standard TypeScript
 * compiler. Source uses .ts for Node's native tests; declarations use .js so
 * consumers need no nonstandard import-extension compiler setting.
 */
import fs from 'node:fs';
import path from 'node:path';
import {createRequire} from 'node:module';
import {fileURLToPath} from 'node:url';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const web = path.join(root, 'web');
const require = createRequire(path.join(web, 'package.json'));
let ts;
try { ts = require(process.env.TYPESCRIPT_MODULE || 'typescript'); }
catch { throw new Error('Browser type build requires TypeScript 5.9.3; run npm install --prefix web or set TYPESCRIPT_MODULE'); }

const configPath = path.join(web, 'tsconfig.types.json');
const read = ts.readConfigFile(configPath, ts.sys.readFile);
const config = ts.parseJsonConfigFileContent(read.config ?? {}, ts.sys, web);
const diagnostics = [...(read.error ? [read.error] : []), ...config.errors];

// Optional validation/build installations may live outside this repository.
// Use KaTeX's own declarations, never a competing ambient module definition.
if (process.env.KATEX_MODULE) {
  const katexModule = require.resolve(process.env.KATEX_MODULE);
  const katexTypes = path.resolve(path.dirname(katexModule), '../types/katex.d.ts');
  if (!fs.existsSync(katexTypes)) throw new Error(`KaTeX native declarations not found: ${katexTypes}`);
  config.options.paths = {...config.options.paths, katex: [katexTypes]};
}

const host = ts.createCompilerHost(config.options);
const emitted = [];
const writeFile = host.writeFile.bind(host);
host.writeFile = (file, text, ...args) => {
  if (!file.endsWith('.d.ts')) throw new Error(`Unexpected browser type output: ${file}`);
  // TypeScript has already parsed and emitted these declarations. Rewrite only
  // its quoted relative module specifiers, never source or arbitrary strings.
  const portable = text.replace(/(\bfrom\s+["']|\bimport\s*\(\s*["'])(\.{1,2}\/[^"'\r\n]+)\.ts(["'])/g,
    '$1$2.js$3');
  writeFile(file, portable, ...args);
  emitted.push(file);
};
const program = ts.createProgram(config.fileNames, config.options, host);
diagnostics.push(...ts.getPreEmitDiagnostics(program));
if (!diagnostics.some(d => d.category === ts.DiagnosticCategory.Error))
  diagnostics.push(...program.emit().diagnostics);
if (diagnostics.length) {
  process.stderr.write(ts.formatDiagnosticsWithColorAndContext(diagnostics, {
    getCanonicalFileName: name => name, getCurrentDirectory: () => root,
    getNewLine: () => '\n',
  }));
  if (diagnostics.some(d => d.category === ts.DiagnosticCategory.Error)) process.exit(1);
}
for (const entry of ['index', 'mount', 'navigation'])
  if (!emitted.includes(path.join(web, 'dist/types', `${entry}.d.ts`)))
    throw new Error(`Missing public browser declaration: ${entry}`);
process.stdout.write(`Browser declarations: ${emitted.length} files in web/dist/types\n`);
