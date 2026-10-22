import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {execFileSync} from 'node:child_process';
import assert from 'node:assert/strict';
import {presentationOf, checkPresentation} from '../../web/contract.ts';
import {renderPlan} from '../../web/render.ts';
import {katexRenderer} from '../../web/katex.ts';
import {createRequire} from 'node:module';
const require = createRequire(new URL('../../web/package.json', import.meta.url));
const katex = require('katex');
const root = fileURLToPath(new URL('../../', import.meta.url));
const directory = path.resolve(process.argv[2] ?? path.join(root, 'tests/contract'));
const files = fs.readdirSync(directory).filter(name => /^(valid-v[3456].*|leanweb-plan-.*)\.json$/.test(name))
  .sort().map(name => path.join(directory, name));
assert.ok(files.length, 'No captured plans found');
const command = process.env.LEANPRINT_PRESENTATION_COMMAND
  ? JSON.parse(process.env.LEANPRINT_PRESENTATION_COMMAND)
  : ['lake', 'env', 'lean', '--run', 'tests/Presentation.lean'];
const lines = execFileSync(command[0], [...command.slice(1), ...files],
  {cwd: root, encoding: 'utf8', maxBuffer: 32 * 1024 * 1024}).trim().split('\n');
assert.equal(lines.length, files.length);
let canonicalBytes = 0, presentationBytes = 0;
files.forEach((file, i) => {
  const raw = fs.readFileSync(file), plan = JSON.parse(raw), compact = JSON.parse(lines[i]);
  checkPresentation(compact);
  const projected = presentationOf(plan);
  assert.deepEqual(compact, projected, `Lean/TypeScript projection: ${file}`);
  const options = {renderMath: katexRenderer(katex), interactiveReferences: true};
  assert.deepEqual(renderPlan(projected, options), renderPlan(plan, options), `HTML, math, links, trace: ${file}`);
  canonicalBytes += raw.length; presentationBytes += Buffer.byteLength(lines[i]);
});
console.log(JSON.stringify({plans: files.length, canonicalBytes, presentationBytes}));
