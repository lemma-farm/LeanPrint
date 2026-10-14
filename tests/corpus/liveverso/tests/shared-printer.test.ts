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
import { mathOptions, presentationMathOptions } from '../src/mathOptions';
// Compare the consumed presentation contract; retained Lean expression internals
// can differ in local IDs and diagnostic fallback policy between LSP and export.
function layoutView(t: any): any {
  const latex = (e: any) => typeof e === 'string' ? e : e?.tex;
  if (t.kind === 'formula') return { kind: t.kind, tex: latex(t.expr) };
  if (t.kind === 'group') return { kind: t.kind, role: t.role, label: t.label, children: t.children.map(layoutView) };
  return { kind: t.kind, label: t.label, assumptions: t.assumptions,
    bindings: t.bindings.map((b: any) => ({ name: b.nameTex, binding: b.bindingTex,
      type: latex(b.type), value: latex(b.value), isProp: b.isProp, instance: b.instance })), body: layoutView(t.body) };
}

const project = process.env.LIVEVERSO_MATHLIB_PROJECT;
const selectedPrinter = process.env.LIVEVERSO_PRINTER;
test(selectedPrinter ? 'PDF export and preview share frozen release primitives'
  : 'PDF export, workspace preview and shipped snapshot share mathematical primitives', { skip: !project, timeout: 180000 }, async () => {
  const scratch = await fs.mkdtemp(path.join(os.tmpdir(), 'liveverso-parity-'));
  const fixture = String.raw`import LeanPrint.Mathematics
import LeanPrint.Export
open Filter MeasureTheory
noncomputable section
/-- Ordinary limits. -/
@[tex] def ordinary (f : ℝ → ℝ) (a b : ℝ) := Tendsto f (nhds a) (nhds b)
/-- Right limits. -/
@[tex] def rightLimit (f : ℝ → ℝ) (a b : ℝ) := Tendsto f (nhdsWithin a (Set.Ioi a)) (nhds b)
/-- Limits at infinity. -/
@[tex] def infinityLimit (f : ℝ → ℝ) (b : ℝ) := Tendsto f atTop (nhds b)
/-- Measurability retains the measure. -/
@[tex] def measurable (f : ℝ → ℝ) (μ : Measure ℝ) := AEStronglyMeasurable f μ
/-- Norms retain the measure. -/
@[tex] def normValue (f : ℝ → ℝ) (μ : Measure ℝ) := eLpNorm f 2 μ
/-- Integrals retain the domain. -/
@[tex] def integralValue (f : ℝ → ℝ) (U : Set ℝ) := ∫ x in U, f x

def scopedOperation (x : ℝ) := x + 1
@[tex_name r"\mathsf{Base}"] def scopedName (x : ℝ) := x
@[renders_as r"\mathsf{Global}(#1)" (priority := 100)]
notation "GlobalRule(" x ")" => scopedOperation x
namespace ThisNotation
@[renders_as r"\mathsf{Scoped}(#1)" (priority := 200)]
scoped notation "ScopedRule(" x ")" => scopedOperation x
attribute [scoped tex_notation r"\Theta(@x@)"] scopedName
end ThisNotation
namespace LowerPriority
@[renders_as r"\mathsf{Lower}(#1)" (priority := 150)]
scoped notation "LowerRule(" x ")" => scopedOperation x
end LowerPriority
/-- Scoped rules are inactive until opened. -/
@[tex] def beforeOpening (x : ℝ) := scopedOperation x + scopedName x
section
open ThisNotation LowerPriority
/-- Priority wins over the order of opening namespaces. -/
@[tex] def afterOpening (x : ℝ) := scopedOperation x + scopedName x
section
@[renders_as r"\mathsf{Local}(#1)" (priority := 300)]
local notation "LocalRule(" x ")" => scopedOperation x
attribute [local tex_name r"\Lambda"] scopedName
/-- Local overrides. -/
@[tex] def locallyOverridden (x : ℝ) := scopedOperation x + scopedName x
end
/-- Leaving the local scope restores the namespace's rules. -/
@[tex] def scopedRestored (x : ℝ) := scopedOperation x + scopedName x
end
/-- Leaving the open scope restores global rules. -/
@[tex] def globallyRestored (x : ℝ) := scopedOperation x + scopedName x
section
open scoped ThisNotation
/-- Opening only scoped notation works too. -/
@[tex] def scopedOnly (x : ℝ) := scopedOperation x + scopedName x
end

section
@[renders_as r"\mathsf{Earlier}(#1)" (priority := 300)]
local notation "EarlierRule(" x ")" => scopedOperation x
@[renders_as r"\mathsf{Later}(#1)" (priority := 300)]
local notation "LaterRule(" x ")" => scopedOperation x
@[renders_as r"\mathsf{Special}(#1)" (priority := 400)]
local notation "SpecialRule(" x ")" => scopedOperation (x + 2)
/-- Failed high-priority matches fall through; the newest equal-priority rule wins. -/
@[tex] def equalPriority (x : ℝ) := scopedOperation x
/-- The higher-priority specialized rule wins when its pattern actually matches. -/
@[tex] def specificPattern (x : ℝ) := scopedOperation (x + 2)
end
/-- A bundled function space is introduced in readable prose. -/
@[tex] def schwartzParameter (f : SchwartzMap (ℝ × ℝ) ℝ) : Prop := f (0, 0) = 0
/-- Independent parameters may precede hypotheses in the presentation. -/
@[tex] def groupedContext (d : ℕ) (_hd : 3 ≤ d) (p q : ℝ) (_hp : 1 < p) (_hq : 1 < q) : Prop := d = d
@[tex_name "T"] axiom ProofIndexed (h : True) : Type
/-- A genuinely proof-dependent type retains its order. -/
@[tex] def dependentContext (n : ℕ) (h : True) (x : ProofIndexed h) (_hx : True) (y : ℕ) : Prop := n = n
open scoped BigOperators
/-- Matrix notation comes from the common profile. -/
@[tex] def traceValue (A : Matrix (Fin 2) (Fin 2) ℝ) := A.trace
/-- Normalized integrals come from the common profile. -/
@[tex] def averageValue (f : ℝ → ℝ) (U : Set ℝ) := ⨍ x in U, f x
/-- Essential infima come from the common profile. -/
@[tex] def lowerValue (f : ℝ → ℝ) (U : Set ℝ) := essInf f (volume.restrict U)
/-- Averaged sums carry their browser macro in the declaration. -/
@[tex] def finiteAverageValue (n : ℕ) (f : Fin n → ℝ) := (∑ i, f i) / (Fintype.card (Fin n) : ℝ)
/-- Chains stay inside their quantifier and almost-everywhere scopes. -/
@[tex] def nestedBounds (μ : Measure ℝ) (P : ℝ → Prop) (f : ℝ → ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ᵐ x ∂μ, P x ∧ ∀ ξ : ℝ, a ≤ f x ξ ∧ f x ξ ≤ b
/-- Explicit typed bounds and existential restrictions use one shared layout. -/
@[tex] def boundedLayout : Prop := ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ε < R
`;
  try {
    const runtime = await prepareSemanticRuntime({ root: project!, runtime: path.resolve('backend'),
      extension: process.cwd(), storage: path.resolve('.semantic-cache'), leanPrintPath: selectedPrinter, log: () => {} });
    const pdfPrinter = selectedPrinter ?? path.join(project!, 'tools/leanprint');
    await runProcess(runtime.lean, ['--root', pdfPrinter, '-o', path.join(scratch, 'Math.olean'), path.join(pdfPrinter, 'Math.lean')], { cwd: project!, env: runtime.env });
    runtime.env.LEAN_PATH = scratch + path.delimiter + runtime.env.LEAN_PATH;
    const output = path.join(scratch, 'export.json');
    const file = path.join(scratch, 'Primitives.lean');
    await fs.writeFile(file, 'import Math\n' + fixture + `\n#export_document pretty ${JSON.stringify(output)} title "Shared primitives"\n`);
    await runProcess(runtime.lean, [file], { cwd: project!, env: runtime.env });
    const pdf = JSON.parse(await fs.readFile(output, 'utf8')).declarations;
    await runProcess('python3', ['-c', 'import sys,json; sys.path.insert(0,sys.argv[1]); from document import Document; data=json.load(open(sys.argv[2])); data["declarations"]=data["declarations"][17:]; Document(data).build()', path.join(project!, 'tools/leanprint'), output], { cwd: project! });
    assert.ok(runtime.imports.includes('LeanPrint.AnalysisPresentation'));
    assert.ok(pdf[17].definition.body.tex.includes('\\operatorname{tr}'));
    assert.ok(pdf[18].definition.body.tex.includes('avg'));
    assert.ok(pdf[19].definition.body.tex.includes('inf'));
    assert.ok(pdf[20].definition.body.tex.includes('\\PrintAverageSum'));
    assert.ok(pdf[20].htmlMacros['\\PrintAverageSum']);
    assert.equal(pdf[21].definition.body.logical.kind, 'scope');
    const chain = pdf[21].definition.body.logical.body.children[1].body;
    assert.equal(chain.kind, 'formula', 'a single comparison chain does not need an All hold list');
    assert.equal(chain.expr.kind, 'presentation');
    assert.equal(chain.expr.sources.length, 2, 'both original inequalities remain available');
    assert.ok(pdf[0].definition.body.tex.includes('\\lim_'));
    assert.ok(pdf[1].definition.body.tex.includes('a^{+}'), pdf[1].definition.body.tex);
    assert.ok(pdf[2].definition.body.tex.includes('+\\infty'));
    assert.ok(pdf[3].definition.body.tex.includes('is a.e. strongly measurable'));
    assert.ok(pdf[6].definition.body.tex.includes('\\mathsf{Global}'));
    assert.ok(pdf[7].definition.body.tex.includes('\\mathsf{Scoped}'));
    assert.ok(pdf[7].definition.body.tex.includes('\\Theta'));
    assert.ok(pdf[8].definition.body.tex.includes('\\mathsf{Local}'));
    assert.ok(pdf[8].definition.body.tex.includes('\\Lambda'));
    assert.equal(pdf[9].definition.body.tex, pdf[7].definition.body.tex);
    assert.equal(pdf[10].definition.body.tex, pdf[6].definition.body.tex);
    assert.equal(pdf[11].definition.body.tex, pdf[7].definition.body.tex);
    assert.equal(pdf[12].definition.body.tex, '\\mathsf{Later}(x)');
    assert.equal(pdf[13].definition.body.tex, '\\mathsf{Special}(x)');
    assert.match(pdf[14].definition.parameters[0].bindingTex, /Schwartz function/);
    assert.ok(pdf[14].definition.parameters[0].bindingTex.includes('\\times'));
    assert.ok(pdf[14].definition.parameters[0].bindingTex.includes('\\to'));
    assert.deepEqual(pdf[15].definition.parameters.map((p: any) => p.name), ['d', 'p', 'q', '_hd', '_hp', '_hq']);
    assert.deepEqual(pdf[16].definition.parameters.map((p: any) => p.name), ['n', 'h', 'x', 'y', '_hx']);
    for (const printer of new Set([selectedPrinter, path.resolve('integrations/leanprint')])) {
      const rt = await prepareSemanticRuntime({ root: project!, runtime: path.resolve('backend'),
        extension: process.cwd(), storage: path.resolve('.semantic-cache'), leanPrintPath: printer, log: () => {} });
      const worker = new SemanticWorker(rt, () => {});
      try {
        for (const [i, doc] of regions(fixture).filter(r => r.kind === 'declaration').entries()) {
          const result = await worker.render(path.join(project!, 'SharedPrimitives.lean'), fixture, 1, doc.end - 1);
          const compact = await worker.render(path.join(project!, 'SharedPrimitives.lean'), fixture, 1, doc.end - 1, true);
          assert.deepEqual(declarationHtml(compact.declaration).formulas, declarationHtml(result.declaration).formulas,
            'Compact transport must preserve PDF/live formulas, including scoped notation and typed bounds');
          if (i === 14) assert.equal(result.declaration.definition.parameters[0].bindingTex,
            pdf[i].definition.parameters[0].bindingTex, 'PDF and live Schwartz binders use the same prose and function spaces');
          if (i >= 15) assert.deepEqual(result.declaration.definition.parameters.map((p: any) => p.name),
            pdf[i].definition.parameters.map((p: any) => p.name), 'PDF and preview share the dependency-safe context order');
          assert.deepEqual(layoutView(result.declaration.definition.body.logical), layoutView(pdf[i].definition.body.logical),
            'HTML and PDF consume the same semantic layout, not just the same flat TeX');
          const tex = result.declaration.definition.body.tex;
          assert.equal(tex, pdf[i].definition.body.tex, `${printer ?? 'workspace'}: ${pdf[i].name}`);
          assert.doesNotThrow(() => katex.renderToString(tex, { ...presentationMathOptions(result.declaration.htmlMacros), throwOnError: true, strict: 'ignore' }));
        }
      } finally { worker.dispose(); }
    }
  } finally { await fs.rm(scratch, { recursive: true, force: true }); }
});
