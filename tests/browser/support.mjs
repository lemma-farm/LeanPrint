/** Shared setup for browser regressions. Uses the package's installed tools. */
import path from 'node:path';
import {createRequire} from 'node:module';
import {spawnSync} from 'node:child_process';

export const root = path.resolve(import.meta.dirname, '../..');
export const require = createRequire(path.join(root, 'web/package.json'));

export function buildRuntime(destination, ...options) {
  const result = spawnSync(process.execPath,
    [path.join(root, 'scripts/build_browser_runtime.mjs'), destination, ...options],
    {cwd: root, env: process.env, encoding: 'utf8'});
  if (result.error) throw result.error;
  if (result.status !== 0) throw new Error(result.stderr || result.stdout);
  return destination;
}
