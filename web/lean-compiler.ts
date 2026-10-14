/** Node host adapter for the public Lean stdin compiler and plan export command.
 * No source buffer is saved. Lean owns elaboration, interpretation and validation.
 */
import {spawn} from 'node:child_process';
import {createHash} from 'node:crypto';
import {mkdtemp, readFile, rm} from 'node:fs/promises';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {compilerResult, sourceHash, SnapshotMismatchError,
  type CompilerResult, type RequestSnapshot} from './live.ts';
import {declarationsOf} from './plan.ts';

export interface LeanCompilerOptions {
  readonly cwd: string;
  readonly leanPath: string;
  readonly profile: string;
  readonly mode: 'pretty' | 'reference';
  /** Complete build identity for permitted imports, including toolchain identity.
   * Build stamps must incorporate transitive dependencies (scripts/build.py does).
   */
  readonly dependencyIdentityFiles: readonly string[];
  readonly leanExecutable?: string;
  readonly timeoutMs?: number;
}
export interface LeanPlan {
  schema: number;
  contractVersion: number;
  blocks: unknown[];
  [key: string]: unknown;
}
export class CompilerContextChangedError extends Error {}

async function dependencyIdentity(options: LeanCompilerOptions): Promise<string> {
  const digest = createHash('sha256');
  digest.update(JSON.stringify(['leanprint.compiler.v1', options.profile, options.mode,
    options.leanPath, options.leanExecutable ?? 'lean']));
  for (const path of options.dependencyIdentityFiles) {
    digest.update(JSON.stringify(path));
    const bytes = await readFile(path);
    digest.update(String(bytes.length));
    digest.update(bytes);
  }
  return digest.digest('hex');
}

function leanString(value: string): string {
  let escaped = '"';
  for (const char of value) {
    if (char === '"' || char === '\\') escaped += '\\' + char;
    else if (char.codePointAt(0)! < 32) escaped += `\\u{${char.codePointAt(0)!.toString(16)}}`;
    else escaped += char;
  }
  return escaped + '"';
}

async function runLean(input: string, options: LeanCompilerOptions, signal: AbortSignal): Promise<void> {
  if (signal.aborted) throw new DOMException('Compilation cancelled', 'AbortError');
  return new Promise((resolve, reject) => {
    const child = spawn(options.leanExecutable ?? 'lean', ['--stdin'], {
      cwd: options.cwd, env: {...process.env, LEAN_PATH: options.leanPath},
      stdio: ['pipe', 'pipe', 'pipe'],
    });
    let diagnostics = '', failure: Error | undefined;
    let killTimer: ReturnType<typeof setTimeout> | undefined;
    const stop = (error: Error) => {
      failure ??= error;
      child.kill('SIGTERM');
      killTimer ??= setTimeout(() => child.kill('SIGKILL'), 1000);
      killTimer.unref();
    };
    const cancel = () => stop(new DOMException('Compilation cancelled', 'AbortError'));
    signal.addEventListener('abort', cancel, {once: true});
    // The signal can change between the initial check and listener registration.
    if (signal.aborted) cancel();
    const timeout = setTimeout(() => stop(new Error('Lean compilation timed out')),
      options.timeoutMs ?? 60_000);
    const collect = (bytes: Buffer) => {
      if (diagnostics.length < 1_048_576) diagnostics += bytes.toString('utf8');
      else stop(new Error('Lean diagnostic output exceeded 1 MiB'));
    };
    child.stdout.on('data', collect);
    child.stderr.on('data', collect);
    child.stdin.on('error', error => { failure ??= error; });
    child.on('error', error => { failure ??= error; });
    // Wait for process close, including on abort. Rejecting immediately would
    // release the scheduler slot while the process could still be running.
    child.on('close', (code, reason) => {
      clearTimeout(timeout);
      if (killTimer) clearTimeout(killTimer);
      signal.removeEventListener('abort', cancel);
      if (failure) reject(failure);
      else if (code !== 0) reject(new Error(`Lean failed (${code ?? reason}):\n${diagnostics}`));
      else resolve();
    });
    child.stdin.end(input);
  });
}

/** Bind one compiler service to an immutable profile and actual build identity.
 * The supplied source must import LeanPrint.Compile and select declarations with
 * native LeanPrint commands/attributes. This adapter supports whole-document
 * selection only; it does not infer selections from source strings.
 */
export async function createLeanCompiler(options: LeanCompilerOptions) {
  if (!['pretty', 'reference'].includes(options.mode))
    throw new TypeError('Compiler mode must be pretty or reference');
  if (!options.dependencyIdentityFiles.length)
    throw new TypeError('Compiler dependency identity files must not be empty');
  const configured: LeanCompilerOptions = Object.freeze({...options,
    dependencyIdentityFiles: Object.freeze([...options.dependencyIdentityFiles])});
  const dependencyFingerprint = await dependencyIdentity(configured);
  const context = Object.freeze({profile: configured.profile, dependencyFingerprint});
  const compile = async (request: RequestSnapshot, signal: AbortSignal): Promise<CompilerResult<LeanPlan>> => {
    const consumed = Object.freeze({...request, ...context});
    if (request.profile !== context.profile || request.dependencyFingerprint !== context.dependencyFingerprint)
      throw new SnapshotMismatchError('Request compiler context does not match the configured service');
    if (request.selectionKey !== 'document')
      throw new Error('The stdin compiler adapter supports selectionKey "document"');
    if (await sourceHash(consumed.sourceText) !== consumed.sourceHash)
      throw new SnapshotMismatchError('Unsaved source bytes do not match their SHA-256');
    if (await dependencyIdentity(configured) !== dependencyFingerprint)
      throw new CompilerContextChangedError('Compiler dependencies changed before compilation');
    const scratch = await mkdtemp(join(tmpdir(), 'leanprint-live-'));
    try {
      const output = join(scratch, 'plan.json');
      // Export control is appended after the exact authored buffer; the buffer
      // itself is neither rewritten on disk nor reconstructed from parsed text.
      const input = consumed.sourceText + '\n\n#export_document plan ' + configured.mode
        + ' ' + leanString(output) + ' title "Live preview"\n';
      try {
        await runLean(input, configured, signal);
      } catch (error) {
        if (signal.aborted) throw error;
        throw new Error(`Snapshot ${consumed.uri} version ${consumed.version}: ${String(error)}`,
          {cause: error});
      }
      if (signal.aborted) throw new DOMException('Compilation cancelled', 'AbortError');
      if (await dependencyIdentity(configured) !== dependencyFingerprint)
        throw new CompilerContextChangedError('Compiler dependencies changed during compilation');
      const plan = JSON.parse(await readFile(output, 'utf8')) as LeanPlan;
      try { declarationsOf(plan); }
      catch (error) {
        throw new Error(`Lean returned an unsupported or malformed plan: ${String(error)}`,
          {cause: error});
      }
      return compilerResult(consumed, plan);
    } finally {
      await rm(scratch, {recursive: true, force: true});
    }
  };
  return Object.freeze({context, compile});
}
