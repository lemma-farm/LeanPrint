import { test } from 'node:test';
import assert from 'node:assert/strict';
import * as fs from 'node:fs/promises';
import * as os from 'node:os';
import * as path from 'node:path';
import { prepareSemanticRuntime } from '../src/semanticRuntime';
import { SemanticWorker } from '../src/semantic';
import { regions, containedDeclarationDocs } from '../src/documents';

const root = process.env.LIVEVERSO_MATHLIB_PROJECT;
test('native import invalidation and field-first declaration ownership', { skip: !root, timeout: 180000 }, async () => {
  const storage = await fs.mkdtemp(path.join(os.tmpdir(), 'liveverso-startup-test-'));
  let worker: SemanticWorker | undefined;
  try {
    const runtime = await prepareSemanticRuntime({ root: root!, runtime: path.resolve('backend'),
      extension: process.cwd(), storage, log: () => {} });
    worker = new SemanticWorker(runtime, () => {});
    const filename = path.join(root!, 'LiveVersoStartupValidation.lean');
    const text = `import Mathlib.MeasureTheory.Integral.Bochner.Set
/-- Owner caption. -/
structure StartupRecord where
  /-- First field. -/
  a : Nat
  /-- Second field. -/
  b : Nat
/-- Next declaration. -/
def startupNext := 0
`;
    const docs = regions(text);
    const result = await worker.render(filename, text, 1, docs[2].end - 1);
    assert.equal(result.declaration.name, 'StartupRecord');
    assert.equal(result.docLine, 1);
    const owned = containedDeclarationDocs(docs, text, result.docLine!, result.endLine);
    assert.deepEqual(owned, docs.slice(0, 3), 'An inner field requested first maps back to the parent section');
    assert.ok(worker.affectedBy(runtime.sourceFiles![0]), 'Shared printer edits invalidate the worker');
    assert.ok(worker.affectedBy(path.join(root!, '.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/MeasureTheory/Integral/Bochner/Set.olean')),
      'Lean reports the imported artifact even when its declarations were not referenced');
    assert.ok(!worker.affectedBy(path.join(root!, 'Unrelated.lean')));
    assert.ok(!worker.affectedBy(path.join(root!, '.lake/build/lib/lean/Unrelated.olean')));
    assert.ok(worker.affectedBy(path.join(root!, 'lake-manifest.json')));
    const again = await worker.render(filename, text, 1, docs[0].end - 1);
    assert.equal(again.declaration.name, result.declaration.name);
  } finally {
    worker?.dispose();
    await fs.rm(storage, { recursive: true, force: true });
  }
});
