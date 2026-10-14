import { test } from 'node:test';
import assert from 'node:assert/strict';
import * as fs from 'node:fs/promises';
import * as path from 'node:path';
import * as os from 'node:os';
import { prepareSemanticRuntime } from '../src/semanticRuntime';
import { SemanticWorker } from '../src/semantic';
import { regions, containedDeclarationDocs } from '../src/documents';
import { declarationHtml } from '../src/leanprintLayout';
import { runProcess } from '../src/process';

const root = process.env.LIVEVERSO_MATHLIB_PROJECT;
test('shared local exposure agrees with the eager registry and preserves PDF selection', {skip: !root, timeout: 90000}, async () => {
  const runtime = await prepareSemanticRuntime({root: root!, runtime: path.resolve('backend'), extension: process.cwd(), storage: path.resolve('.semantic-cache'), leanPrintPath: process.env.LIVEVERSO_PRINTER, log: () => {}});
  await runProcess(runtime.lean, ['tools/leanprint/tests/LocalExposure.lean'], {cwd: root!, env: runtime.env, timeoutMs: 30000});
});

test('cancelling a native Lean render waiting for elaboration releases navigation', {skip: !root, timeout: 90000}, async () => {
  const runtime = await prepareSemanticRuntime({root: root!, runtime: path.resolve('backend'), extension: process.cwd(), storage: path.resolve('.semantic-cache'), leanPrintPath: process.env.LIVEVERSO_PRINTER, log: () => {}});
  const worker = new SemanticWorker(runtime, () => {}, {compact: true});
  const file = path.join(root!, 'RenderCancelFixture.lean');
  const source = `import Mathlib.Data.Real.Basic
/-- Available before the slow command. -/
def early (x : ℝ) := x + 1
run_cmd IO.sleep 6000
/-- Still being elaborated. -/
def late (x : ℝ) := x + 2
`;
  const docs = regions(source);
  try {
    const first = await worker.render(file, source, 1, docs[0].end - 1);
    const pending = worker.render(file, source, 1, docs[1].end - 1);
    const rejected = assert.rejects(pending, /Superseded/);
    await new Promise(resolve => setTimeout(resolve, 30));
    const started = performance.now();
    worker.cancelRender();
    await rejected;
    const next = await worker.render(file, source, 1, docs[0].end - 1);
    assert.equal(next.declaration.name, first.declaration.name);
    assert.equal(next.timing?.cacheHit, true);
    assert.ok(performance.now() - started < 1500, 'navigation must not wait for the six-second command');
  } finally {worker.dispose();}
});

test('cancelling a native render interrupts printing already running inside Lean', {skip: !root, timeout: 90000}, async () => {
  const runtime = await prepareSemanticRuntime({root: root!, runtime: path.resolve('backend'), extension: process.cwd(), storage: path.resolve('.semantic-cache'), leanPrintPath: process.env.LIVEVERSO_PRINTER, log: () => {}});
  const worker = new SemanticWorker(runtime, () => {}, {compact: true});
  const scratch = await fs.mkdtemp(path.join(os.tmpdir(), 'liveverso-cancel-'));
  const started = path.join(scratch, 'started'), stopped = path.join(scratch, 'stopped');
  const source = `import Mathlib.Data.Real.Basic
open Lean Meta LeanTeX
/-- Ready immediately. -/
def available := 1
def slowRender (x : ℝ) := x
latex_pp_app_rules (const := slowRender)
  | _, #[x] => do
    IO.FS.writeFile ${JSON.stringify(started)} "started"
    try
      for _ in [:500] do
        IO.sleep 10
        Lean.Core.checkInterrupted
      IO.FS.writeFile ${JSON.stringify(path.join(scratch, 'completed'))} "completed"
      latexPP x
    finally
      IO.FS.writeFile ${JSON.stringify(stopped)} "stopped"
/-- This printer waits until cancelled. -/
def expensive (x : ℝ) := slowRender x
`;
  const waitFor = async (file: string, timeout: number) => {
    const deadline = performance.now() + timeout;
    while (!await fs.stat(file).catch(() => undefined)) {
      assert.ok(performance.now() < deadline, `Timed out waiting for ${file}`);
      await new Promise(resolve => setTimeout(resolve, 10));
    }
  };
  try {
    const docs = regions(source);
    const file = path.join(root!, 'RenderActiveCancelFixture.lean');
    await worker.render(file, source, 1, docs[0].end - 1);
    const pending = worker.render(file, source, 1, docs.at(-1)!.end - 1);
    const rejected = assert.rejects(pending, /Superseded/);
    await waitFor(started, 15000);
    worker.cancelRender();
    await rejected;
    await waitFor(stopped, 1500);
    assert.equal(await fs.stat(path.join(scratch, 'completed')).catch(() => undefined), undefined,
      'the printer must stop before its five-second workload completes');
    assert.equal((await worker.render(file, source, 1, docs[0].end - 1)).timing?.cacheHit, true);
  } finally {
    worker.dispose();
    await fs.rm(scratch, {recursive: true, force: true});
  }
});

test('snapshot cache survives later edits but invalidates changed declarations and notation', {skip: !root, timeout: 180000}, async () => {
  const runtime = await prepareSemanticRuntime({root: root!, runtime: path.resolve('backend'), extension: process.cwd(), storage: path.resolve('.semantic-cache'), leanPrintPath: process.env.LIVEVERSO_PRINTER, log: () => {}});
  const worker = new SemanticWorker(runtime, () => {}, {compact: true});
  const file = path.join(root!, 'RenderCacheFixture.lean');
  const original = `import Mathlib.Data.Real.Basic
@[tex_name "A"] def operation (x : ℝ) := x + 1
/-- Render this statement. -/
def displayed (x : ℝ) := operation x

def later := 0
`;
  const offset = (text: string) => regions(text).at(-1)!.end - 1;
  const visible = (r: any) => declarationHtml(r.declaration).formulas;
  try {
    const first = await worker.render(file, original, 1, offset(original));
    const dependencies = (worker as any).importedArtifacts;
    assert.equal(first.timing?.cacheHit, false);
    const again = await worker.render(file, original, 1, offset(original));
    assert.equal(again.timing?.cacheHit, true);
    assert.deepEqual(visible(again), visible(first));
    const later = original.replace('def later := 0', 'def later := 42');
    const reused = await worker.render(file, later, 2, offset(original));
    assert.equal(reused.timing?.cacheHit, true, 'Lean retained this exact command snapshot');
    assert.equal((worker as any).importedArtifacts, dependencies, 'Reuse resolved paths only after Lean confirms the same dependencies');
    const renamed = later.replace('tex_name "A"', 'tex_name "B"');
    const updated = await worker.render(file, renamed, 3, offset(original));
    assert.equal(updated.timing?.cacheHit, false, 'upstream notation re-elaborates the command');
    assert.notDeepEqual(visible(updated), visible(first));
    const edited = renamed.replace(':= operation x', ':= operation (x + 2)');
    const changed = await worker.render(file, edited, 4, offset(original));
    assert.equal(changed.timing?.cacheHit, false);
    assert.notDeepEqual(visible(changed), visible(updated));
    const raw = await worker.render(file, edited, 4, offset(original), false);
    assert.equal(raw.timing?.cacheHit, false, 'full export and compact presentation have separate cache entries');
    assert.deepEqual(visible(raw), visible(changed));
    const bad = edited.replace('x + 1', 'x + "bad"');
    await assert.rejects(worker.render(file, bad, 5, offset(original)), /error|type|mismatch/i);
  } finally {worker.dispose();}
});

test('a long document retains small checked declarations within the bounded cache', {skip: !root, timeout: 180000}, async () => {
  const runtime = await prepareSemanticRuntime({root: root!, runtime: path.resolve('backend'), extension: process.cwd(), storage: path.resolve('.semantic-cache'), leanPrintPath: process.env.LIVEVERSO_PRINTER, log: () => {}});
  const worker = new SemanticWorker(runtime, () => {}, {compact: true});
  const file = path.join(root!, 'LongRenderCacheFixture.lean');
  const source = 'import Mathlib.Data.Nat.Basic\n' + Array.from({length: 160}, (_, i) =>
    `/-- Entry ${i}. -/\ndef entry${i} (x : Nat) := x + ${i}\n`).join('');
  const docs = regions(source);
  try {
    const first = await worker.render(file, source, 1, docs[0].end - 1);
    for (const doc of docs.slice(1)) await worker.render(file, source, 1, doc.end - 1);
    const reused = await worker.render(file, source + '\n-- trailing edit\n', 2, docs[0].end - 1);
    assert.equal(reused.timing?.cacheHit, true, 'small declarations must survive a traversal beyond 128 entries');
    assert.deepEqual(declarationHtml(reused.declaration).formulas, declarationHtml(first.declaration).formulas);
    const changed = source.replace('x + 0', 'x + 999');
    const invalidated = await worker.render(file, changed, 3, docs[0].end - 1);
    assert.equal(invalidated.timing?.cacheHit, false);
    assert.notDeepEqual(declarationHtml(invalidated.declaration).formulas, declarationHtml(first.declaration).formulas);
  } finally {worker.dispose();}
});

test('compact presentation preserves every displayed formula on Coarse De Giorgi, CKN and KdV', {skip: !root, timeout: 360000}, async () => {
  const runtime = await prepareSemanticRuntime({root: root!, runtime: path.resolve('backend'), extension: process.cwd(), storage: path.resolve('.semantic-cache'), leanPrintPath: process.env.LIVEVERSO_PRINTER, log: () => {}});
  const worker = new SemanticWorker(runtime, () => {});
  let compared = 0;
  try {
    for (const name of ['CoarseDeGiorgi', 'CKN', 'KdV']) {
      const file = path.join(root!, `AnalysisDefsTargets/${name}.lean`);
      const source = await fs.readFile(file, 'utf8');
      const docs = regions(source).filter(d => d.kind === 'declaration');
      const skipped = new Set();
      for (const doc of docs) {
        if (skipped.has(doc)) continue;
        const full = await worker.render(file, source, 1, doc.end - 1, false);
        const compact = await worker.render(file, source, 1, doc.end - 1, true);
        assert.equal(compact.declaration.name, full.declaration.name);
        assert.deepEqual(declarationHtml(compact.declaration).formulas, declarationHtml(full.declaration).formulas, full.declaration.name);
        assert.equal(compact.declaration.leanType, full.declaration.leanType);
        ++compared;
        for (const child of containedDeclarationDocs(docs, source, full.docLine ?? full.startLine, full.endLine)) skipped.add(child);
      }
    }
    assert.ok(compared > 65);
    console.log(`Compared ${compared} actual declarations in full and compact modes.`);
  } finally {worker.dispose();}
});
