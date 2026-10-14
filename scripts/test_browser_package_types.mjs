/** Check the packed package as a separate strict NodeNext TypeScript consumer.
 * No repository sources or installed dependency trees are copied for validation.
 */
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {createRequire} from 'node:module';
import {spawnSync} from 'node:child_process';

const root = path.resolve(import.meta.dirname, '..');
const web = path.join(root, 'web');
const require = createRequire(path.join(web, 'package.json'));
const tsModule = require.resolve(process.env.TYPESCRIPT_MODULE || 'typescript');
const tsc = path.resolve(path.dirname(tsModule), '../bin/tsc');
const scratch = fs.mkdtempSync(path.join(os.tmpdir(), 'leanprint-package-types-'));
const run = (command, args, cwd = root) => {
  const result = spawnSync(command, args, {cwd, env: process.env, encoding: 'utf8'});
  if (result.status !== 0) throw new Error(result.stdout + result.stderr);
  return result.stdout;
};
try {
  run(process.execPath, [path.join(root, 'scripts/build_browser_types.mjs')]);
  const packed = JSON.parse(run('npm', ['pack', '--ignore-scripts', '--json', '--pack-destination', scratch], web));
  run('tar', ['-xf', path.join(scratch, packed[0].filename), '-C', scratch]);
  const scope = path.join(scratch, 'node_modules/@leanprint');
  fs.mkdirSync(scope, {recursive: true});
  const installed = path.join(scope, 'render');
  fs.renameSync(path.join(scratch, 'package'), installed);
  const manifest = JSON.parse(fs.readFileSync(path.join(installed, 'package.json'), 'utf8'));
  for (const key of ['.', './mount', './navigation']) {
    const target = manifest.exports[key].types;
    assert.match(target, /^\.\/dist\/types\/.+\.d\.ts$/);
    assert(fs.existsSync(path.join(installed, target)), `Packed public declaration missing: ${target}`);
    assert(fs.existsSync(path.join(installed, manifest.exports[key].import)),
      'Build browser JavaScript before testing the packed package');
  }
  fs.writeFileSync(path.join(scratch, 'package.json'), '{"private":true,"type":"module"}\n');
  fs.writeFileSync(path.join(scratch, 'tsconfig.json'), JSON.stringify({
    compilerOptions: {target: 'ES2022', module: 'NodeNext', moduleResolution: 'NodeNext',
      lib: ['ES2022', 'DOM', 'DOM.Iterable'], strict: true, noEmit: true},
    files: ['consumer.ts'],
  }));
  fs.writeFileSync(path.join(scratch, 'consumer.ts'), `
import {decodePlan, declarationsOf, renderPlan, type RenderPlan, type PlannedDeclaration,
  type PlannedLogical, type Formula, type SourceSpan, type NavigationContext} from '@leanprint/render';
import {mountDeclaration, mountLeanPrint, type DeclarationMountInput,
  type MountedDeclaration, type MountOptions} from '@leanprint/render/mount';
import {attachNavigation, type NavigationBindings} from '@leanprint/render/navigation';
declare const raw: unknown;
declare const container: HTMLElement;
const plan: RenderPlan = decodePlan(raw);
const declarations: PlannedDeclaration[] = declarationsOf(plan);
const body: PlannedLogical = declarations[0].displayBody;
const formula: Formula | null = body.kind === 'formula' ? body.expr : null;
const source: SourceSpan | null = formula?.source ?? null;
const handlers: NavigationBindings = {onActivate(_target, context: NavigationContext) {
  const revision: string | number | undefined = context.hostRevision;
  void revision;
}};
const options: MountOptions = handlers;
const input: DeclarationMountInput = {occurrenceId: 'host/1', revision: 1, plan};
const mounted: MountedDeclaration = mountDeclaration(container, input, options);
mounted.update({...input, revision: 2});
mountLeanPrint(container, plan, options).dispose();
attachNavigation(container, handlers)();
renderPlan(plan, {renderMath: tex => tex});
void source;
`);
  run(process.execPath, [tsc, '--project', path.join(scratch, 'tsconfig.json')], scratch);
  fs.copyFileSync(path.join(root, 'tests/contract/valid-v2.json'), path.join(scratch, 'plan.json'));
  run(process.execPath, ['--input-type=module', '-e', `
    import assert from 'node:assert/strict';
    import fs from 'node:fs';
    import {decodePlan, renderPlan, RenderError} from '@leanprint/render';
    import {mountDeclaration} from '@leanprint/render/mount';
    import {attachNavigation} from '@leanprint/render/navigation';
    const plan = decodePlan(JSON.parse(fs.readFileSync('plan.json', 'utf8')));
    assert.ok(renderPlan(plan, {renderMath: tex => tex}).html);
    assert.equal(typeof RenderError, 'function');
    assert.equal(typeof mountDeclaration, 'function');
    assert.equal(typeof attachNavigation, 'function');
  `], scratch);
  process.stdout.write('Packed browser types: strict external NodeNext consumer passes\n');
  process.stdout.write('Packed browser JavaScript: public imports and pure rendering pass without DOM globals\n');
} finally { fs.rmSync(scratch, {recursive: true, force: true}); }
