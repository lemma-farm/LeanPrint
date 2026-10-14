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
test('documented commands and titled sections preserve identity and scope in live and full rendering', { skip: !project, timeout: 180000 }, async () => {
  const runtime = await prepareSemanticRuntime({ root: project!, runtime: path.resolve('backend'),
    extension: process.cwd(), storage: path.resolve('.semantic-cache'), log: () => {} });
  const worker = new SemanticWorker(runtime, () => {});
  const source = String.raw`import Mathlib.Data.Real.Basic
namespace LiveVersoNotation
@[tex "Outer heading"] section Outer
variable (x : ℝ)
/-- A decorated section keeps ordinary section variables. -/
@[tex] def outer (y : ℝ) : ℝ := x + y
def localOperation (a : ℝ) : ℝ := a
@[tex "Inner heading"] section Inner
attribute [local tex_name r"\mathsf{Local}"] localOperation
/-- A local attribute decorates an existing declaration. -/
@[tex] def localName (a : ℝ) : ℝ := localOperation a
/-- Native local notation with a mathematical legend. -/
@[renders_as r"\ensuremath{\mathcal A(#1)}"]
local notation "LVDoc(" a ")" => a + (1 : ℝ)
/-- Plain notation stays visible as source. -/
local notation "LVPlain" => (1 : ℝ)
/-- A standard mixfix is also a notation command. -/
local infix:65 " ⊞ " => HAdd.hAdd
/-- This declaration inherits the inner title and active notation. -/
@[tex] def usesNotation (a : ℝ) : ℝ := a + 1
/-- Private definitions are resolved by Lean. -/
private abbrev hidden (a : ℝ) : ℝ := a + 1
/-- The enclosing structure. -/
structure Record where
  /-- A nested field comment selects Record. -/
  value : ℝ
end Inner
/-- Ending a nested section restores its parent's title. -/
@[tex] def afterInner : ℝ := x
end Outer
/-- Ending the section restores both title and notation scope. -/
@[tex] def afterOuter (a : ℝ) : ℝ := a + 1
end LiveVersoNotation
run_cmd do
  let entries := LeanPrint.entries.getState (← Lean.getEnv)
  let headings := entries.map (·.sectionTitle)
  unless headings == #["Outer heading", "Inner heading", "Inner heading", "Outer heading", ""] do
    throwError "Section titles did not follow Lean scopes: {headings}"
`;
  const filename = path.join(project!, 'LiveVersoNotation.lean');
  const results = [];
  try {
    for (const doc of regions(source).filter(r => r.kind === 'declaration')) {
      const live = await worker.render(filename, source, 1, doc.end - 1);
      const full = await fullSemantic({ runtime, text: source, filename, offset: doc.end - 1,
        storage: path.resolve('.semantic-cache'), timeoutMs: 120000, log: () => {} });
      assert.equal(full.declaration.kind, live.declaration.kind);
      const formulas = declarationHtml(live.declaration).formulas;
      assert.deepEqual(declarationHtml(full.declaration).formulas, formulas, 'Refresh preserves the declaration’s local notation');
      for (const f of formulas) katex.renderToString(f, { ...mathOptions, throwOnError: true });
      if (doc.source.includes('mathematical legend')) {
        assert.equal(live.declaration.kind, 'notation');
        assert.equal(live.declaration.writtenAs, String.raw`\ensuremath{\mathcal A(a)}`);
        assert.ok(live.declaration.source.includes('local notation "LVDoc("'));
      }
      if (doc.source.includes('Plain notation') || doc.source.includes('standard mixfix')) {
        assert.equal(live.declaration.kind, 'notation');
        assert.ok(live.declaration.source);
      }
      if (doc.source.includes('nested field')) assert.equal(live.declaration.name, 'LiveVersoNotation.Record');
      if (doc.source.includes('Private definitions')) assert.ok(live.declaration.name.endsWith('.hidden'));
      if (live.declaration.name === 'LiveVersoNotation.localName')
        assert.ok(live.declaration.definition.body.tex.includes('mathsf{Local}'));
      if (live.declaration.name === 'LiveVersoNotation.usesNotation')
        assert.equal(live.declaration.definition.body.tex, String.raw`\ensuremath{\mathcal A(a)}`);
      if (live.declaration.name === 'LiveVersoNotation.afterOuter')
        assert.ok(!live.declaration.definition.body.tex.includes('mathcal A'), 'local notation must not leak');
      results.push({ name: live.declaration.name, kind: live.declaration.kind, formulas });
    }
    await fs.mkdir('test-results', { recursive: true });
    await fs.writeFile('test-results/notation-previews.json', JSON.stringify(results, null, 2));
  } finally { worker.dispose(); }
});

