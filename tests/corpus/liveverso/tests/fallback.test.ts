import { test } from 'node:test';
import assert from 'node:assert/strict';
import * as fs from 'node:fs/promises';
import * as path from 'node:path';
import katex from 'katex';
import { SemanticWorker, fullSemantic } from '../src/semantic';
import { prepareSemanticRuntime } from '../src/semanticRuntime';
import { declarationHtml } from '../src/leanprintLayout';
import { regions } from '../src/documents';
import { mathOptions } from '../src/mathOptions';

const project = process.env.LIVEVERSO_MATHLIB_PROJECT;
test('KdV and unknown expressions retain readable Lean fallback alongside mathematical rendering',
  { skip: !project, timeout: 180000 }, async () => {
  const runtime = await prepareSemanticRuntime({ root: project!, runtime: path.resolve('backend'),
    extension: process.cwd(), storage: path.resolve('.semantic-cache'), log: () => {} });
  const worker = new SemanticWorker(runtime, () => {});
  const outputs: any[] = [];
  const check = (d: any) => {
    const layout = declarationHtml(d);
    for (const tex of layout.formulas)
      assert.doesNotThrow(() => katex.renderToString(tex, { ...mathOptions, throwOnError: true, strict: 'ignore' }));
    assert.ok(layout.formulas.every(f => !f.includes('\\PrintUnsupported')));
    return layout;
  };
  try {
    const filename = path.join(project!, 'AnalysisDefsTargets/KdV.lean');
    const source = await fs.readFile(filename, 'utf8');
    for (const doc of regions(source).filter(r => r.kind === 'declaration')) {
      const start = performance.now();
      const result = await worker.render(filename, source, 1, doc.end - 1);
      const elapsedMs = performance.now() - start;
      const layout = check(result.declaration);
      if (result.declaration.name.endsWith('.HasH1Regularity')) {
        assert.ok(layout.formulas.some(f => f.includes('is a.e. strongly measurable')));
        assert.ok(layout.formulas.every(f => !f.includes('with respect to')), 'inherited Euclidean volume is recognized through named type synonyms');
        assert.ok(layout.formulas.some(f => f.includes('\\lim_')), 'shared limit primitive replaces Tendsto');
        assert.ok(layout.formulas.every(f => !f.includes('Tendsto') && !f.includes('AEStronglyMeasurable')));
        assert.ok(layout.formulas.some(f => f.includes('L^{') || f.includes('L^')), 'supported norm notation survives');
        assert.ok(layout.formulas.some(f => f.includes('L^{2}')), 'a formula starting with Lean code still retains its supported math');
        assert.equal(result.declaration.fields.find((f: any) => f.name === 'functionMemLp').type.body.leanSource, undefined);
        const full = await fullSemantic({ runtime, text: source, filename, offset: doc.end - 1,
          storage: path.resolve('.semantic-cache'), timeoutMs: 120000, log: () => {} });
        check(full.declaration);
      }
      outputs.push({ name: result.declaration.name, elapsedMs, formulas: layout.formulas });
    }
    const fixture = String.raw`import Mathlib.Data.Real.Basic
namespace LiveVersoFallback
/-- Mixed Lean and mathematics. -/
def mixed (s : String) : Nat := s.length + 1
/-- Literal characters cannot become TeX or HTML instructions. -/
def literal : String := "a_b%$&#{}~^\\evil <img src=x>"
section
attribute [local tex_name r"\operatorname{len}"] String.length
/-- An explicit presentation automatically replaces the fallback. -/
def annotated (s : String) : Nat := s.length + 1
end
/-- Ending a local annotation restores the fallback. -/
def restored (s : String) : Nat := s.length + 1
end LiveVersoFallback
`;
    const file = path.join(project!, 'LiveVersoFallback.lean');
    const values: Record<string, any> = {};
    for (const doc of regions(fixture).filter(r => r.kind === 'declaration')) {
      const result = await worker.render(file, fixture, 1, doc.end - 1);
      check(result.declaration);
      values[result.declaration.name.split('.').at(-1)!] = result.declaration.definition.body.tex;
    }
    assert.match(values.mixed, /\\LeanCode\{.*length.*\}.*\+.*1/);
    assert.ok(!values.annotated.includes('\\LeanCode{'));
    assert.ok(values.annotated.includes('\\operatorname{len}'));
    assert.equal(values.restored, values.mixed);
    assert.ok(values.literal.includes('\\textbackslash{}evil'));
    assert.ok(values.literal.includes('\\_'));
    assert.ok(values.literal.includes('\\%'));
    const edited = fixture.replace('s.length + 1', 's.length + 2');
    const first = regions(edited).find(r => r.kind === 'declaration')!;
    const changed = await worker.render(file, edited, 2, first.end - 1);
    assert.notEqual(changed.declaration.definition.body.tex, values.mixed);
    check(changed.declaration);
    await fs.mkdir('test-results', { recursive: true });
    await fs.writeFile('test-results/kdv-fallback.json', JSON.stringify({ declarations: outputs, fixtures: values }, null, 2));
  } finally { worker.dispose(); }
});

