import { test } from 'node:test';
import assert from 'node:assert/strict';
import * as path from 'node:path';
import { plainMath } from '../src/navigation';
import { SemanticWorker, fullSemantic } from '../src/semantic';
import { prepareSemanticRuntime } from '../src/semanticRuntime';
import { regions } from '../src/documents';
import { declarationHtml } from '../src/leanprintLayout';

test('interactive wrappers preserve nested TeX grouping and literal braces', () => {
  assert.equal(plainMath(String.raw`\htmlData{lean-ref=1}{\frac{a}{\htmlData{lean-ref=2}{b}}} + \{x\}`), String.raw`\frac{a}{b} + \{x\}`);
  assert.equal(plainMath(String.raw`\htmlData{other=1}{x}`), String.raw`\htmlData{other=1}{x}`);
});
const project = process.env.LIVEVERSO_MATHLIB_PROJECT;
test('rendered references resolve local, private, field and imported declarations through Lean', { skip: !project, timeout: 180000 }, async () => {
  const runtime = await prepareSemanticRuntime({ root: project!, runtime: path.resolve('backend'), extension: process.cwd(),
    storage: path.resolve('.semantic-cache'), log: () => {} });
  const worker = new SemanticWorker(runtime, () => {});
  const source = String.raw`import Mathlib.Analysis.SpecialFunctions.Sqrt
namespace NavigationFixture
/-- Energy documentation with <literal> text. -/
@[tex_name r"\mathcal E"] def energy (x : ℝ) := x * x
private def hidden (x : ℝ) := x + 1
/-- A field with documentation. -/
structure Data where
  /-- Field documentation. -/
  value : ℝ
/-- Uses local, private and imported definitions. -/
noncomputable def uses (d : Data) := energy d.value + hidden d.value + Real.sqrt d.value
end NavigationFixture
`;
  const filename = path.join(project!, 'NavigationFixture.lean');
  const docs = regions(source).filter(r => r.kind === 'declaration');
  try {
    const offset = docs.at(-1)!.end - 1;
    const result = await worker.render(filename, source, 1, offset);
    const refs = result.declaration.references;
    assert.ok(result.declaration.interactive.definition.body.tex.includes('\\htmlData'));
    assert.ok(result.declaration.interactive.definition.body.tex.includes('\\htmlData{lean-ref=0}'), 'local operands block inherited operator hover');
    assert.ok(!result.declaration.definition.body.tex.includes('\\htmlData'));
    const html = declarationHtml(result.declaration).html;
    assert.ok(html.includes('data-lean-ref'));
    for (const name of ['NavigationFixture.energy', 'NavigationFixture.Data.value', 'Real.sqrt']) {
      const ref = refs.find((r: any) => r.name === name); assert.ok(ref, name);
      const details = await worker.describe(filename, source, 1, offset, ref.name);
      assert.ok(details.range, name); assert.ok(details.uri?.endsWith('.lean'), name);
      if (name === 'NavigationFixture.energy') {
        assert.ok(details.doc.includes('Energy documentation'));
        assert.ok(details.signature.includes('ℝ'));
        assert.equal(details.range!.start.line, 3, 'injected imports do not shift source navigation');
      }
      if (name === 'Real.sqrt') assert.ok(details.uri!.includes('Mathlib/Analysis/Real/Sqrt.lean'));
    }
    const hidden = refs.find((r: any) => r.name.includes('hidden')); assert.ok(hidden);
    const details = await worker.describe(filename, source, 1, offset, hidden.name);
    assert.equal(details.range!.start.line, 4);
    const full = await fullSemantic({ runtime, text: source, filename, offset, storage: path.resolve('.semantic-cache'), timeoutMs: 120000, log: () => {} });
    assert.equal(full.declaration.definition.body.tex, result.declaration.definition.body.tex);
    assert.ok(full.declaration.references.some((r: any) => r.name === 'Real.sqrt'));
    const fullHidden = full.declaration.references.find((r: any) => r.name.includes('hidden'));
    assert.equal((await worker.describe(filename, source, 1, offset, fullHidden.name)).range!.start.line, 4);
  } finally { worker.dispose(); }
});
