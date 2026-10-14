import { test } from 'node:test';
import assert from 'node:assert/strict';
import * as fs from 'node:fs/promises';
import * as os from 'node:os';
import * as path from 'node:path';
import { regions } from '../src/documents';
import { prepareSemanticRuntime } from '../src/semanticRuntime';
import { SemanticWorker } from '../src/semantic';
import { runProcess } from '../src/process';

test('#render regions ignore strings and comments and retain repeated inclusions', () => {
  const text = `-- #render Fake
/- #render Fake -/
def s := "#render Fake"
def r := r#"#render Fake"#
/-! Introduction. -/
#render A.δ
#render A.«a name» as "Friendly title"
#render A.δ
`;
  const docs = regions(text);
  assert.equal(docs.length, 4);
  assert.deepEqual(docs.slice(1).map(d => text.slice(d.start, d.end)),
    ['#render A.δ', '#render A.«a name» as "Friendly title"', '#render A.δ']);
  assert.ok(docs.slice(1).every(d => d.included && !d.source));
});

const root = process.env.LIVEVERSO_MATHLIB_PROJECT;
test('#render shares imported declaration selection, titles, and order with PDF export', { skip: !root, timeout: 180000 }, async () => {
  const scratch = await fs.mkdtemp(path.join(os.tmpdir(), 'liveverso-render-test-'));
  let worker: SemanticWorker | undefined;
  try {
    const runtime = await prepareSemanticRuntime({ root: root!, runtime: path.resolve('backend'),
      extension: process.cwd(), storage: scratch, log: () => {} });
    runtime.env.LEAN_PATH = scratch + path.delimiter + runtime.env.LEAN_PATH;
    const imported = path.join(scratch, 'RenderFixture.lean');
    await fs.writeFile(imported, `import LeanPrint.Export
namespace RenderFixture
/-- The original description. -/
@[tex "Original title"] def chosen (n : Nat) := n + 1
@[tex] def unwanted := 42
end RenderFixture
`);
    await runProcess(runtime.lean, ['--root', scratch, '-o', path.join(scratch, 'RenderFixture.olean'), imported],
      { cwd: root!, env: runtime.env });
    const output = path.join(scratch, 'curated.json');
    const text = `import RenderFixture
import LeanPrint.Mathematics
/-! A reader's guide. -/
@[tex "Background"] section
#render RenderFixture.chosen
#render RenderFixture.chosen as "Revisited"
@[tex "Local result"] def localResult := 2
end
#export_document pretty ${JSON.stringify(output)} title "Guide"
`;
    const filename = path.join(scratch, 'Guide.lean');
    await fs.writeFile(filename, text);
    await runProcess(runtime.lean, [filename], { cwd: root!, env: runtime.env });
    const pdf = JSON.parse(await fs.readFile(output, 'utf8'));
    assert.deepEqual(pdf.declarations.map((d: any) => [d.name, d.title]), [
      ['RenderFixture.chosen', 'Original title'], ['RenderFixture.chosen', 'Revisited'], ['localResult', 'Local result']]);
    assert.ok(pdf.declarations.every((d: any) => d.section === 'Background'));
    worker = new SemanticWorker(runtime, () => {});
    const includes = regions(text).filter(d => d.included);
    for (const [i, region] of includes.entries()) {
      const result = await worker.render(filename, text, 1, region.end - 1);
      assert.equal(result.declaration.name, 'RenderFixture.chosen');
      assert.equal(result.declaration.title, pdf.declarations[i].title);
      assert.equal(result.declaration.doc, pdf.declarations[i].doc);
      assert.equal(result.declaration.doc.trim(), 'The original description.');
      assert.equal(result.declaration.definition.body.tex, pdf.declarations[i].definition.body.tex);
      assert.equal(result.startLine, 4 + i);
    }
    await assert.rejects(runProcess(runtime.lean, ['--stdin', filename], { cwd: root!, env: runtime.env,
      input: 'import LeanPrint.Export\n#render MissingDeclaration\n' }), /Unknown constant|Unknown identifier/);
  } finally { worker?.dispose(); await fs.rm(scratch, { recursive: true, force: true }); }
});
