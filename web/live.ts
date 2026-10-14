/** Immutable request/result boundary and bounded live compilation scheduler.
 * Browser transport only; mathematical interpretation remains in Lean.
 */
export interface SourceSnapshot {
  uri: string;
  session: string;
  version: number;
  sourceText: string;
  /** SHA-256 of the exact UTF-8 sourceText, lowercase hexadecimal. */
  sourceHash: string;
  selectionKey: string;
  profile: string;
  dependencyFingerprint: string;
}
export interface RequestSnapshot extends Readonly<SourceSnapshot> { readonly generation: number }
export interface CheckedPlan<T> { readonly snapshot: RequestSnapshot; readonly plan: Readonly<T> }
export interface CompilerResult<T> extends CheckedPlan<T> {
  readonly envelopeSchema: 1;
  /** SHA-256 binding source, selection, compiler context and request identity. */
  readonly requestHash: string;
}
export type Compiler<T> = (snapshot: RequestSnapshot, signal: AbortSignal) => Promise<CompilerResult<T>>;
export class StaleVersionError extends Error {}
export class SnapshotMismatchError extends Error {}

function freezeJson<T>(value: T, seen = new WeakSet<object>()): Readonly<T> {
  if (value && typeof value === 'object' && !seen.has(value)) {
    seen.add(value);
    for (const child of Object.values(value)) freezeJson(child, seen);
    Object.freeze(value);
  }
  return value;
}

export async function sourceHash(text: string): Promise<string> {
  const bytes = await crypto.subtle.digest('SHA-256', new TextEncoder().encode(text));
  return Array.from(new Uint8Array(bytes), byte => byte.toString(16).padStart(2, '0')).join('');
}

export async function requestHash(snapshot: RequestSnapshot): Promise<string> {
  return sourceHash(JSON.stringify(['leanprint.request.v1', snapshot.uri, snapshot.session,
    snapshot.version, snapshot.sourceHash, snapshot.selectionKey, snapshot.profile,
    snapshot.dependencyFingerprint, snapshot.generation]));
}

function sameSnapshot(a: RequestSnapshot | undefined, b: RequestSnapshot | undefined): boolean {
  return !!a && !!b && a.generation === b.generation
    && a.uri === b.uri && a.session === b.session && a.version === b.version
    && a.sourceText === b.sourceText && a.sourceHash === b.sourceHash
    && a.selectionKey === b.selectionKey && a.profile === b.profile
    && a.dependencyFingerprint === b.dependencyFingerprint;
}

/** Compiler-side envelope construction. Call with the source/context actually
 * consumed by the compiler, after checking its dependency identity. This is an
 * integrity contract, not attestation of arbitrary untrusted compiler code.
 */
export async function compilerResult<T>(consumed: RequestSnapshot, plan: T): Promise<CompilerResult<T>> {
  const snapshot = Object.freeze({...consumed});
  if (await sourceHash(snapshot.sourceText) !== snapshot.sourceHash)
    throw new SnapshotMismatchError('Compiler source bytes do not match their SHA-256');
  const copiedPlan = structuredClone(plan);
  return freezeJson({envelopeSchema: 1 as const, snapshot,
    requestHash: await requestHash(snapshot), plan: copiedPlan});
}

interface Job<T> {
  snapshot: RequestSnapshot;
  compile: Compiler<T>;
  publish: (result: CheckedPlan<T>) => void;
  resolve: (published: boolean) => void;
  reject: (error: unknown) => void;
  controller: AbortController;
}

/** One running compiler plus one replaceable newest pending request per view.
 * Abort is advisory: a cancelled compiler retains its slot until it settles.
 * A compiler that never settles blocks further compilation, keeping work bounded.
 */
export class LivePlanClient<T extends object> {
  private generation = 0;
  private current?: RequestSnapshot;
  private active?: Job<T>;
  private pending?: Job<T>;
  private versions = new Map<string, number>();

  get snapshot(): RequestSnapshot | undefined { return this.current; }
  get workload(): Readonly<{running: number; pending: number}> {
    return Object.freeze({running: this.active ? 1 : 0, pending: this.pending ? 1 : 0});
  }

  invalidate(): void {
    this.generation++;
    this.current = undefined;
    this.pending?.resolve(false);
    this.pending = undefined;
    this.active?.controller.abort();
  }

  async request(source: SourceSnapshot, compile: Compiler<T>,
      publish: (result: CheckedPlan<T>) => void): Promise<boolean> {
    if (!Number.isSafeInteger(source.version) || source.version < 0)
      throw new TypeError('Source version must be a nonnegative safe integer');
    for (const key of ['uri', 'session', 'sourceText', 'sourceHash', 'selectionKey',
      'profile', 'dependencyFingerprint'] as const)
      if (typeof source[key] !== 'string') throw new TypeError(`Snapshot ${key} must be a string`);
    const documentKey = JSON.stringify([source.uri, source.session]);
    const previous = this.versions.get(documentKey);
    if (previous !== undefined && source.version < previous)
      throw new StaleVersionError(`Version ${source.version} is older than ${previous}`);
    this.versions.set(documentKey, source.version);
    const snapshot: RequestSnapshot = Object.freeze({...source, generation: ++this.generation});
    this.current = snapshot;
    return new Promise<boolean>((resolve, reject) => {
      const job = {snapshot, compile, publish, resolve, reject, controller: new AbortController()};
      this.pending?.resolve(false);
      if (this.active) {
        this.pending = job;
        this.active.controller.abort();
      } else {
        this.pending = undefined;
        this.start(job);
      }
    });
  }

  isCurrent(snapshot: RequestSnapshot): boolean { return sameSnapshot(this.current, snapshot); }

  private start(job: Job<T>): void {
    this.active = job;
    void this.run(job);
  }

  private async run(job: Job<T>): Promise<void> {
    try {
      if (await sourceHash(job.snapshot.sourceText) !== job.snapshot.sourceHash)
        throw new SnapshotMismatchError('Request source bytes do not match their SHA-256');
      if (!this.isCurrent(job.snapshot) || job.controller.signal.aborted) {
        job.resolve(false);
        return;
      }
      // Copy immediately on receipt: subsequent producer mutation cannot race
      // asynchronous integrity checks or mutate the eventually published plan.
      const received = await job.compile(job.snapshot, job.controller.signal);
      if (!this.isCurrent(job.snapshot) || job.controller.signal.aborted) {
        job.resolve(false);
        return;
      }
      const response = structuredClone(received);
      if (response?.envelopeSchema !== 1 || !sameSnapshot(response.snapshot, job.snapshot)
          || response.requestHash !== await requestHash(job.snapshot))
        throw new SnapshotMismatchError('Compiler result belongs to a different request snapshot');
      const result = freezeJson({snapshot: job.snapshot, plan: response.plan});
      // Hashing and compilation may both yield; recheck at publication itself.
      if (!this.isCurrent(job.snapshot) || job.controller.signal.aborted) {
        job.resolve(false);
        return;
      }
      job.publish(result);
      job.resolve(true);
    } catch (error) {
      if (!this.isCurrent(job.snapshot) || job.controller.signal.aborted) job.resolve(false);
      else job.reject(error);
    } finally {
      if (this.active === job) this.active = undefined;
      const next = this.pending;
      this.pending = undefined;
      if (next) this.start(next);
    }
  }
}
