import { test } from 'node:test';
import assert from 'node:assert/strict';
import * as fs from 'node:fs/promises';
import * as path from 'node:path';
import * as os from 'node:os';
import katex from 'katex';
import { prepareSemanticRuntime } from '../src/semanticRuntime';
import { SemanticWorker, fullSemantic } from '../src/semantic';
import { runProcess } from '../src/process';
import { regions } from '../src/documents';
import { declarationHtml } from '../src/leanprintLayout';
import { mathOptions } from '../src/mathOptions';

const project = process.env.LIVEVERSO_MATHLIB_PROJECT;
const fixture = String.raw`import LeanPrint.Mathematics
import LeanPrint.Export
namespace DestructuringCompatibility
structure Inner where
  first : ℝ
  positive : 0 < first
  second : ℝ
structure Outer where
  inner : Inner
  third : ℝ
structure Dependent where
  n : ℕ
  values : Fin n → ℝ
attribute [tex_name "I"] Inner
attribute [tex_name "O"] Outer
attribute [tex_name "D"] Dependent
attribute [tex_name "a"] Inner.first
attribute [tex_name "b"] Inner.second
attribute [tex_name "i"] Outer.inner
attribute [tex_name "c"] Outer.third
attribute [tex_name "n"] Dependent.n
attribute [tex_name "v"] Dependent.values
/-- Nested native destructuring retains the actual receivers. -/
@[tex] def nested (record : Outer) : ℝ :=
  let ⟨inside, z⟩ := record
  let ⟨x, _, y⟩ := inside
  x + y + z
/-- Bindings remain within their quantifier. -/
@[tex] def quantified : Prop :=
  ∀ record : Inner,
    let ⟨x, hx, y⟩ := record
    x < y → 0 < y
/-- The second field depends on the first. -/
@[tex] def dependent (record : Dependent) : ℝ :=
  let ⟨count, values⟩ := record
  ∑ i : Fin count, values i
/-- A complete product pattern folds into a definition parameter. -/
@[tex] def paired (point : ℝ × ℝ) : ℝ :=
  let ⟨x, y⟩ := point
  x + y
/-- A complete product pattern folds into a quantified binder. -/
@[tex] def quantifiedPair : Prop :=
  ∀ point : ℝ × ℝ,
    let ⟨x, y⟩ := point
    x < y
/-- Anonymous components must not be silently introduced. -/
@[tex] def partialPair (point : ℝ × ℝ) : ℝ :=
  let ⟨x, _⟩ := point
  x
/-- Keep the receiver when the body uses it independently. -/
@[tex] def receiverPair (point : ℝ × ℝ) : Prop :=
  let ⟨x, y⟩ := point
  point = (x, y)
/-- The destructured parameter need not be the last binder. -/
@[tex] def earlyPair : Prop :=
  ∀ point : ℝ × ℝ, ∀ r : ℝ,
    let ⟨x, y⟩ := point
    x + y < r
/-- A dependent later parameter retains the original receiver. -/
@[tex] def dependentParameter (point : ℝ × ℝ) (_h : point.1 = point.1) : ℝ :=
  let ⟨x, y⟩ := point
  x + y
/-- A multi-constructor match is not a record destructure. -/
@[tex] def alternatives (o : Option ℝ) : ℝ :=
  match o with
  | none => 0
  | some x => x
end DestructuringCompatibility
`;
function destructures(value: any): any[] {
  if (!value || typeof value !== 'object') return [];
  return [...(value.kind === 'destructure' ? [value] : []), ...Object.entries(value)
    .filter(([key]) => key !== 'interactive').flatMap(([, child]) => destructures(child))];
}
function bindings(value: any): any {
  return destructures(value).map(d => d.bindings.map((b: any) => ({ name: b.name, field: b.field, isProp: b.isProp })));
}
test('PDF, live preview, snapshot and refresh share native record destructuring', { skip: !project, timeout: 180000 }, async () => {
  const scratch = await fs.mkdtemp(path.join(os.tmpdir(), 'liveverso-destructure-'));
  try {
    const runtime = await prepareSemanticRuntime({ root: project!, runtime: path.resolve('backend'), extension: process.cwd(),
      storage: path.join(scratch, 'adapter'), log: () => {} });
    const output = path.join(scratch, 'pdf.json');
    const file = path.join(scratch, 'Destructuring.lean');
    // PDF strict export need not support general pattern matches; test that live
    // fallback separately rather than registering presentation for Option.
    const pdfSource = fixture.slice(0, fixture.indexOf('/-- A multi-constructor')) + '\nend DestructuringCompatibility\n';
    await fs.writeFile(file, pdfSource + `\n#export_document pretty ${JSON.stringify(output)} title "Destructuring"\n`);
    await runProcess(runtime.lean, [file], { cwd: project!, env: runtime.env });
    const pdf = JSON.parse(await fs.readFile(output, 'utf8')).declarations;
    for (const i of [1, 2, 3, 4, 7]) assert.equal(destructures(pdf[i]).length, 0);
    for (const i of [5, 6]) assert.equal(destructures(pdf[i]).length, 1);
    for (const printer of [undefined, path.resolve('integrations/leanprint')]) {
      const rt = await prepareSemanticRuntime({ root: project!, runtime: path.resolve('backend'), extension: process.cwd(),
        storage: path.join(scratch, 'adapter'), leanPrintPath: printer, log: () => {} });
      const worker = new SemanticWorker(rt, () => {});
      const filename = path.join(project!, 'DestructuringCompatibility.lean');
      try {
        for (const [i, doc] of regions(fixture).filter(r => r.kind === 'declaration').entries()) {
          const result = await worker.render(filename, fixture, 1, doc.end - 1);
          const d = result.declaration;
          const layout = declarationHtml(d);
          if (i < pdf.length) {
            assert.deepEqual(bindings(d), bindings(pdf[i]));
            if (i !== 0) assert.equal(layout.html.includes('<strong>Let</strong>'), [5, 6].includes(i));
            if (i === 3 || i === 4 || i === 7) {
              assert.ok(layout.formulas.some(f => f.includes('(x,y)')), 'the product pattern appears in the binder');
              assert.ok(!layout.formulas.some(f => f.includes('point')), 'the replaced binder does not leak into the body');
            }
            for (const formula of layout.formulas) assert.doesNotThrow(() => katex.renderToString(formula, { ...mathOptions, throwOnError: true, strict: 'ignore' }));
            assert.ok(!layout.formulas.some(f => f.includes('hx :=')), 'proof witnesses are not data assignments');
            if (i === 1) assert.ok(layout.html.includes('For every'));
            if (i === 8) {
              assert.ok(d.definition.parameters[0].bindingTex.includes('point'));
              assert.ok(layout.html.includes('lean-fallback'), 'dependent matching keeps Lean rather than folding unsafely');
            }
            if (i === 2) {
              assert.ok(d.definition.parameters[0].bindingTex.includes('count'), 'dependent record introduces its local field names');
              assert.ok(d.definition.body.tex.includes('count'), 'dependent bound retains the local field name');
              const full = await fullSemantic({ runtime: rt, text: fixture, filename, offset: doc.end - 1,
                storage: path.join(scratch, 'adapter'), timeoutMs: 120000, log: () => {} });
              assert.deepEqual(declarationHtml(full.declaration).formulas, layout.formulas);
            }
          } else {
            assert.equal(destructures(d).length, 0);
            assert.ok(layout.html.includes('lean-fallback'), 'general matching stays readable Lean');
          }
        }
        const kdvFile = path.join(project!, 'AnalysisDefsTargets/KdV.lean');
        const kdv = await fs.readFile(kdvFile, 'utf8');
        const solitonDoc = regions(kdv).find(r => r.source.includes('sum of finitely many travelling solitons'))!;
        assert.ok(solitonDoc);
        const soliton = await worker.render(kdvFile, kdv, 2, solitonDoc.end - 1);
        assert.equal(destructures(soliton.declaration).length, 0);
        const layout = declarationHtml(soliton.declaration);
        assert.ok(layout.formulas.some(f => f.includes('(x,t)')), 'KdV introduces the spacetime pair directly');
        assert.ok(!layout.html.includes('<strong>Let</strong>'), 'no separate coordinate assignments');
        const regularityDoc = regions(kdv).find(r => r.source.includes('A strongly continuous'))!;
        const regularity = await worker.render(kdvFile, kdv, 2, regularityDoc.end - 1);
        assert.ok(regularity.declaration.name.endsWith('.HasH1Regularity'));
        assert.equal(regularity.declaration.fields.length, 4,
          'macro-expanded unpack structures retain their documented source range');
        const refreshed = await fullSemantic({ runtime: rt, text: kdv, filename: kdvFile,
          offset: regularityDoc.end - 1, storage: path.join(scratch, 'adapter'),
          timeoutMs: 120000, log: () => {} });
        assert.equal(refreshed.declaration.name, regularity.declaration.name);
      } finally { worker.dispose(); }
    }
  } finally { await fs.rm(scratch, { recursive: true, force: true }); }
});
