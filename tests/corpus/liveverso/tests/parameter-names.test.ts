import { test } from 'node:test';
import assert from 'node:assert/strict';
import * as fs from 'node:fs/promises';
import * as path from 'node:path';
import * as os from 'node:os';
import katex from 'katex';
import { prepareSemanticRuntime } from '../src/semanticRuntime';
import { SemanticWorker } from '../src/semantic';
import { runProcess } from '../src/process';
import { regions } from '../src/documents';
import { declarationHtml } from '../src/leanprintLayout';
import { mathOptions } from '../src/mathOptions';
const project = process.env.LIVEVERSO_MATHLIB_PROJECT;
test('declaration-local names agree across PDF/live/bundled printers and follow variable identities', { skip: !project, timeout: 180000 }, async () => {
  const scratch = await fs.mkdtemp(path.join(os.tmpdir(), 'liveverso-names-'));
  const fixture = String.raw`import LeanPrint.Mathematics
import LeanPrint.Export
@[tex_name r"\mathcal D"] structure Data where
  value : ℝ
/-- A renamed receiver in assumptions and result. -/
@[tex, tex_name r"T" names := (sol := r"\operatorname{Sol}", u := r"u_0")]
def renamed (u : ℝ) (sol : Data) (_h : sol.value = u) : Prop := sol.value = u
/-- Identical source names elsewhere are unaffected. -/
@[tex] def ordinary (sol : Data) : Prop := sol.value = sol.value
/-- Shadowed binders keep their own names. -/
@[tex, tex_name r"Shadow" names := (sol := r"S")]
def shadowed (sol : ℝ) : Prop := sol = 0 ∧ ∀ sol : ℝ, sol = sol
/-- Implicit parameters and dependent types. -/
@[tex, tex_name r"Dep" names := (n := r"M", f := r"F")]
def dependent {n : ℕ} (f : Fin n → ℝ) : Prop := ∀ i, f i = f i
/-- A theorem's telescope shares aliases with its conclusion. -/
@[tex, tex_name r"Identity" names := (sol := r"S")]
theorem identity (sol : ℝ) : sol = sol := rfl
/-- Structure parameters also propagate into fields. -/
@[tex, tex_name r"Bundle" names := (n := r"M")]
structure Bundle (n : ℕ) where
  value : Fin n
/-- Aliases are presentation-only. -/
example (u : ℝ) (sol : Data) (h : sol.value = u) : renamed u sol h = (sol.value = u) := rfl
`;
  try {
    const runtime = await prepareSemanticRuntime({ root: project!, runtime: path.resolve('backend'), extension: process.cwd(), storage: path.join(scratch, 'runtime'), log: () => {} });
    const file = path.join(scratch, 'Names.lean'), output = path.join(scratch, 'export.json');
    await fs.writeFile(file, fixture + `\n#export_document pretty ${JSON.stringify(output)} title "Names"\n`);
    await runProcess(runtime.lean, [file], {cwd: project!, env: runtime.env});
    const pdf = JSON.parse(await fs.readFile(output, 'utf8')).declarations;
    assert.equal(pdf[0].definition.parameters[0].nameTex, 'u_0');
    assert.equal(pdf[0].definition.parameters[1].nameTex, '\\operatorname{Sol}');
    assert.match(pdf[0].definition.parameters[2].type.tex, /operatorname\{Sol\}/);
    assert.match(pdf[0].definition.body.tex, /operatorname\{Sol\}/);
    assert.ok(!JSON.stringify(pdf[1]).includes('operatorname{Sol}'));
    const shadow = pdf[2].definition.body.args[1].expr;
    assert.notEqual(shadow.nameTex, 'S', 'a shadowed sol is a different Lean variable');
    assert.ok(!shadow.body.tex.includes('S'));
    assert.equal(pdf[3].definition.parameters[0].nameTex, 'M');
    assert.ok(pdf[3].definition.parameters[1].type.tex.includes('M'));
    assert.equal(pdf[4].type.nameTex, 'S');
    assert.equal(pdf[4].type.body.tex, 'S = S');
    assert.equal(pdf[5].parameters[0].nameTex, 'M');
    assert.ok(pdf[5].fields[0].type.tex.includes('M'));
    for (const printer of [undefined, path.resolve('integrations/leanprint')]) {
      const rt = await prepareSemanticRuntime({ root: project!, runtime: path.resolve('backend'), extension: process.cwd(), storage: path.join(scratch, printer ? 'bundled' : 'workspace'), leanPrintPath: printer, log: () => {} });
      const worker = new SemanticWorker(rt, () => {});
      try {
        const docs = regions(fixture).filter(r => r.kind === 'declaration').slice(0, 6);
        for (const [i, doc] of docs.entries()) {
          const result = await worker.render(path.join(project!, 'Names.lean'), fixture, 1, doc.end - 1);
          const live = result.declaration;
          assert.equal(live.type.tex, pdf[i].type.tex);
          if (live.definition) assert.equal(live.definition.body.tex, pdf[i].definition.body.tex);
          for (const tex of declarationHtml(live).formulas)
            assert.doesNotThrow(() => katex.renderToString(tex, { ...mathOptions, throwOnError: true, strict: 'ignore' }));
        }
      } finally { worker.dispose(); }
    }
    for (const [aliases, error] of [
      ['unknown := "X"', /Expected one parameter/],
      ['sol := "S", sol := "T"', /Duplicate TeX name/],
      ['sol := ""', /cannot be empty/],
    ] as const) {
      await fs.writeFile(file, `import LeanPrint.Export\n@[tex_name "T" names := (${aliases})]\ndef bad (sol : Nat) := sol\n`);
      await assert.rejects(() => runProcess(runtime.lean, [file], {cwd: project!, env: runtime.env}), error);
    }
  } finally { await fs.rm(scratch, {recursive: true, force: true}); }
});
