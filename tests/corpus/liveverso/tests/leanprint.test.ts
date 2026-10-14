import { test } from 'node:test';
import assert from 'node:assert/strict';
import * as fs from 'node:fs/promises';
import * as path from 'node:path';
import katex from 'katex';
import { minimalChange, SemanticWorker, fullSemantic, type Declaration } from '../src/semantic';
import { declarationHtml, UnsupportedPresentation } from '../src/leanprintLayout';
import { prepareSemanticRuntime } from '../src/semanticRuntime';
import { regions } from '../src/documents';
import { mathOptions } from '../src/mathOptions';

test('incremental Lean edits preserve UTF-16 ranges and unchanged prefixes', () => {
  for (const [before, after] of [['α\n😀 x', 'α\n😃 x'], ['first\nsecond', 'first\nchanged'], ['a\r\nb', 'a\r\nb\n'], ['hello', 'hello'], ['', 'def x := 1']]) {
    const change = minimalChange(before, after);
    const offset = (p: {line: number; character: number}) => before.split('\n').slice(0, p.line).reduce((n, s) => n + s.length + 1, 0) + p.character;
    assert.equal(before.slice(0, offset(change.range.start)) + change.text + before.slice(offset(change.range.end)), after);
  }
});

test('LeanPrint browser layout preserves logical scope and rejects unsupported mathematics', () => {
  const atom = (tex: string) => ({ kind: 'const', tex });
  const d: any = { name: 'scope', title: '<scope>', kind: 'theorem', hasSorry: false, leanType: '∀ x, P x → Q x',
    type: { kind: 'forall', nameTex: 'x', type: atom('X'), tex: '', body: {
      kind: 'forall', isProp: true, type: atom('P(x)'), tex: '', body: atom('Q(x)') } } };
  const { html, formulas } = declarationHtml(d);
  assert.ok(html.indexOf('For every') < html.indexOf('If'));
  assert.ok(html.indexOf('If') < html.indexOf('then'));
  assert.deepEqual(formulas, ['x : X', 'P(x)', 'Q(x)']);
  assert.ok(html.includes('&lt;scope&gt;'));
  d.type.body.body.tex = '\\PrintUnsupported{missing}';
  assert.throws(() => declarationHtml(d), UnsupportedPresentation);
});

test('bounded quantifiers retain other hypotheses and distinguish variable identities', () => {
  const atom = (tex: string) => ({ kind: 'const', tex });
  const membership: any = { kind: 'app', tex: 'x \\in S', fn: { kind: 'const', name: 'Membership.mem' },
    args: [{ explicit: true, expr: atom('S') }, { explicit: true, expr: { kind: 'var', id: 'x-id', tex: 'x' } }] };
  const condition: any = { kind: 'forall', isProp: true, dependent: false, type: membership,
    body: { kind: 'forall', isProp: true, type: atom('P(x)'), body: atom('Q(x)') } };
  const d: any = { name: 'bounded', title: 'bounded', kind: 'theorem', hasSorry: false, leanType: '',
    type: { kind: 'forall', id: 'x-id', nameTex: 'x', type: atom('X'), body: condition } };
  const bounded = declarationHtml(d);
  assert.deepEqual(bounded.formulas, ['x \\in S', 'P(x)', 'Q(x)']);
  assert.ok(bounded.html.indexOf('For every') < bounded.html.indexOf('x \\in S'));
  assert.ok(bounded.html.includes('<strong>If</strong>'));
  membership.args[1].expr.id = 'different-x-id';
  assert.deepEqual(declarationHtml(d).formulas, ['x : X', 'x \\in S', 'P(x)', 'Q(x)']);
  membership.args[1].expr.id = 'x-id';
  condition.dependent = true;
  assert.deepEqual(declarationHtml(d).formulas, ['x : X', 'x \\in S', 'P(x)', 'Q(x)']);
});

test('ensuremath works in nested authored templates without hiding unsupported commands', () => {
  const formula = String.raw`\ensuremath{D_xu_{\ensuremath{d}}} \in L^2(U)`;
  const html = katex.renderToString(formula, { ...mathOptions, throwOnError: true });
  assert.ok(!html.includes('katex-error'));
  assert.throws(() => katex.renderToString(String.raw`\ensuremath{\unknownMacro{x}}`,
    { ...mathOptions, throwOnError: true }));
});

const project = process.env.LIVEVERSO_MATHLIB_PROJECT;
test('parameter and hypothesis groups preserve dependent binder order', () => {
  const atom = (tex: string) => ({ kind: 'const', tex });
  const d: any = { name: 'dependent', title: 'dependent', kind: 'definition', leanType: '',
    definition: { isProp: true, lhs: 'D', body: atom('Q'), parameters: [
      { nameTex: 'x', type: atom('X') },
      { isProp: true, type: atom('P(x)') },
      { nameTex: 'y', type: atom('Y(h)') },
      { isProp: true, type: atom('R(y)') },
    ] } };
  const rendered = declarationHtml(d);
  assert.deepEqual([...rendered.html.matchAll(/logic-label">(Parameters|Hypotheses)/g)].map(m => m[1]),
    ['Parameters', 'Hypotheses', 'Parameters', 'Hypotheses']);
  assert.deepEqual(rendered.formulas, ['D', 'x : X', 'P(x)', 'y : Y(h)', 'R(y)', 'Q']);
});

test('actual CKN declarations export through incremental Lean and all formulas typeset', { skip: !project, timeout: 180000 }, async () => {
  const runtime = await prepareSemanticRuntime({ root: project!, runtime: path.resolve('backend'), extension: process.cwd(), storage: path.resolve('.semantic-cache'), log: () => {} });
  const worker = new SemanticWorker(runtime, () => {});
  const filename = path.join(project!, 'AnalysisDefsTargets/CKN.lean');
  const source = await fs.readFile(filename, 'utf8');
  const docs = regions(source).filter(r => r.kind === 'declaration');
  const names = [], counts = [];
  try {
    for (const doc of docs) {
      const result = await worker.render(filename, source, 1, doc.end - 1);
      const { formulas } = declarationHtml(result.declaration);
      assert.ok(formulas.length > 0 || result.declaration.source, 'mathematical preview or original source command');
      for (const formula of formulas) assert.doesNotThrow(() => katex.renderToString(formula, { ...mathOptions, throwOnError: true, strict: 'ignore' }));
      names.push(result.declaration.name); counts.push(formulas.length);
      if (result.declaration.name === 'Targets.CKN.singularSet') {
        const tex = result.declaration.definition.body.tex;
        assert.ok(tex.includes('\\exists U'), 'shared printer expands the actual neighborhood definition');
        assert.ok(tex.includes('\\operatorname{Open}('), 'the neighborhood predicate takes open sets');
        assert.ok(tex.includes('\\|u\\|'), 'the data argument to Near remains visible');
      }
      if (result.declaration.name === 'Targets.CKN.caffarelliKohnNirenberg') {
        assert.equal(result.declaration.definition.lhs, String.raw`\mathsf{C}(q)`);
      }
      if (doc.source.includes('equations at viscosity')) {
        assert.equal(result.declaration.kind, 'notation');
        assert.match(result.declaration.writtenAs, /NSE/);
        assert.match(result.declaration.source, /SolvesDistributionalNSE/);
      }
      if (doc.source.includes('Square-integrable weak spatial gradient')) {
        assert.equal(result.declaration.name, 'Targets.CKN.HasEnergyRegularityOn', 'field docs select their owning structure');
        assert.ok(formulas.some(f => f.includes('D_xu')), 'authored weak gradient name remains visible');
      }
    }
    assert.ok(names.includes('Targets.CKN.SuitableWeakSolution'), 'select structure, not generated helpers');
    assert.ok(names.includes('Targets.CKN.caffarelliKohnNirenberg'));
    const energyRegion = docs[0];
    const liveEnergy = await worker.render(filename, source, 1, energyRegion.end - 1);
    const fullEnergy = await fullSemantic({ runtime, text: source, filename, offset: energyRegion.end - 1,
      storage: path.resolve('.semantic-cache'), timeoutMs: 120000, log: () => {} });
    assert.deepEqual(declarationHtml(fullEnergy.declaration).formulas, declarationHtml(liveEnergy.declaration).formulas,
      'full CKN check must preserve its local presentation attributes');
    const changed = source.replace('ε₁ ^ 2', 'ε₁ ^ 3');
    assert.notEqual(changed, source);
    const doc = docs.find(d => d.source.includes('Theorem B'))!;
    const before = await worker.render(filename, source, 1, doc.end - 1);
    const after = await worker.render(filename, changed, 2, doc.end - 1);
    assert.notEqual(JSON.stringify(before.declaration.definition.body), JSON.stringify(after.declaration.definition.body), 'an unsaved formal edit must update the expression');
    // Elaborate real expressions to check grouping, names, and authored overrides.
    // This virtual document shares the existing Mathlib dependencies; nothing is saved.
    const styleSource = String.raw`import Mathlib.Data.Real.Basic
namespace LiveVersoStyle
def namedOperation (x y : ℝ) : ℝ := x + y
@[tex_name "\\Phi"] def customName (x : ℝ) : ℝ := x
@[tex_notation "\\lvert @x@ \\rvert"] def customNotation (x : ℝ) : ℝ := x
/-- Application typography. -/
def nestedExample (longVariable : ℝ) : ℝ :=
  namedOperation longVariable (namedOperation (longVariable + 1) longVariable)
/-- Preserve authored names and notation. -/
def overrides (x : ℝ) : ℝ := customName x + customNotation x
/-- Theorem references use the same default. -/
theorem namedTheorem (x : ℝ) : namedOperation x x = x + x := rfl
/-- Leading underscores mute names without erasing binders or merging their identities. -/
def _quietName (_hq __hq trailing_ : ℝ) : ℝ := _hq + __hq + trailing_
/-- Pairings keep both operands, including when they happen to coincide. -/
def pairings (A B : ℝ →L[ℝ] ℝ) : ℝ :=
  AnalysisDefs.Analysis.hilbertSchmidtPairing A B + AnalysisDefs.Analysis.hilbertSchmidtPairing A A
open scoped AnalysisDefs.SpaceTime
example {d : ℕ} (Ω : Set (AnalysisDefs.Space d)) (I : Set ℝ) :
    ((Ω ×ˢ I : Set (AnalysisDefs.Space d × ℝ)) : Set (AnalysisDefs.SpaceTime d)) =
      AnalysisDefs.SpaceTime.cylinder Ω I := rfl
/-- The product region needs no coordinate conversion. -/
def productRegion {d : ℕ} (Ω : Set (AnalysisDefs.Space d)) (I : Set ℝ) : Set (AnalysisDefs.SpaceTime d) :=
  Ω ×ˢ I
/-- A product stays grouped as one predicate argument. -/
def testOnProductRegion {d : ℕ} (Ω : Set (AnalysisDefs.Space d)) (I : Set ℝ)
    (φ : AnalysisDefs.SpaceTime d → ℝ) : Prop :=
  φ ∈ AnalysisDefs.Analysis.TestFunctions (Ω ×ˢ I) ℝ
def explicitRegion {d : ℕ} (Q : Set (AnalysisDefs.Space d × ℝ)) : Set (AnalysisDefs.SpaceTime d) :=
  AnalysisDefs.SpaceTime.toProd ⁻¹' Q
/-- Equal implementations are not assumed to be registered coercions. -/
def unregisteredRegion {d : ℕ} (Ω : Set (AnalysisDefs.Space d)) (I : Set ℝ) : Set (AnalysisDefs.SpaceTime d) :=
  explicitRegion (Ω ×ˢ I)
structure WrappedRegion where
  region : Set ℝ
@[coe] def wrapRegion (s : Set ℝ) : WrappedRegion := ⟨s⟩
local instance : Coe (Set ℝ) WrappedRegion := ⟨wrapRegion⟩
/-- Other libraries can still use ordinary named coercions without display rules. -/
def coercedSet (s : Set ℝ) : WrappedRegion := s
/-- The same set without a wrapper. -/
def ordinarySet (s : Set ℝ) : Set ℝ := s
def ScalarAlias := ℝ
def aliasOperation (x : ScalarAlias) : ScalarAlias := x
@[renders_as "\\mathcal A(#1)"] notation "LVAlias[" x "]" => aliasOperation x
/-- Typed notation accepts an ordinary definitionally equal type synonym. -/
def aliasExample (x : ℝ) : ℝ := aliasOperation x
def forgetType (α : Type) (_x : α) : ℝ := 0
@[renders_as "\\mathcal R(#1)"] notation "LVRealOnly[" x "]" => forgetType ℝ x
/-- A mismatching typed rule must not unfold the operation to force a match. -/
def differentType (n : ℕ) : ℝ := forgetType ℕ n
def evaluateReal (g : ℝ → ℝ) : ℝ := g 0
/-- Fix the second coordinate of an arbitrary product function. -/
def firstCoordinate (f : ℝ × ℕ → ℝ) (n : ℕ) : ℝ :=
  evaluateReal (fun x => f (x, n))
/-- Fix the first coordinate; the variable name and coordinate types are irrelevant. -/
def secondCoordinate (f : ℕ × ℝ → ℝ) (n : ℕ) : ℝ :=
  evaluateReal (fun s => f (n, s))
/-- A coordinate that varies with the binder must remain explicit. -/
def dependentCoordinate (f : ℝ × ℝ → ℝ) : ℝ :=
  evaluateReal (fun s => f (s + 1, s))
/-- Two occurrences of one binder must not become independent dots. -/
def diagonal (f : ℝ × ℝ → ℝ) : ℝ :=
  evaluateReal (fun s => f (s, s))
/-- Dependence of the function itself must remain visible. -/
def dependentFunction (F : ℝ → ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  evaluateReal (fun s => F s (x, s))
/-- Nested scopes can fix an outer variable in an inner section. -/
def nestedSection (f : ℝ × ℝ → ℝ) : ℝ :=
  evaluateReal (fun x => evaluateReal (fun s => f (x, s)))
end LiveVersoStyle
`;
    const styleDocs = regions(styleSource).filter(r => r.kind === 'declaration');
    const styleResults: Declaration[] = [];
    for (const doc of styleDocs) {
      const result = await worker.render(path.join(project!, 'LiveVersoStyle.lean'), styleSource, 1, doc.end - 1);
      for (const formula of declarationHtml(result.declaration).formulas)
        assert.doesNotThrow(() => katex.renderToString(formula, { ...mathOptions, throwOnError: true }));
      styleResults.push(result.declaration);
    }
    const nested = styleResults[0].definition.body.tex;
    assert.match(nested, /^\\operatorname\{namedOperation\}\\enspace \\mathit\{longVariable\}\\enspace \(\\operatorname\{namedOperation\}/);
    assert.match(nested, /\\enspace \(\\mathit\{longVariable\}\s*\+\s*1\)/, 'sum argument must stay grouped');
    assert.match(styleResults[1].definition.body.tex, /\\Phi\(x\)/, 'authored symbol remains in control');
    assert.match(styleResults[1].definition.body.tex, /\\lvert x \\rvert/, 'authored template remains in control');
    assert.ok(declarationHtml(styleResults[2]).formulas.some(f => f.includes('\\operatorname{namedOperation}\\enspace x\\enspace x')));
    const quiet = styleResults[3].definition;
    assert.ok(quiet.lhs.startsWith('\\textcolor{#666666}{\\operatorname{quietName}}'));
    const binderNames = quiet.parameters.map((p: any) => p.nameTex);
    assert.equal(binderNames[0], '\\textcolor{#666666}{\\mathit{hq}}');
    assert.notEqual(binderNames[0], binderNames[1], 'normalizing names must retain collision disambiguation');
    assert.equal(binderNames[2], 'trailing_{}', 'other names retain the existing printer output');
    for (const binder of binderNames) assert.ok(quiet.body.tex.includes(binder), 'binder and occurrence must agree');
    assert.ok(styleResults[4].definition.body.tex.includes('\\langle A,B\\rangle_{\\mathrm{HS}}'));
    assert.ok(styleResults[4].definition.body.tex.includes('\\langle A,A\\rangle_{\\mathrm{HS}}'));
    assert.equal(styleResults[5].definition.body.tex, '\\Omega\\times I');
    assert.equal(styleResults[6].definition.body.tex, '\\varphi \\in C^{\\infty}_{c}(\\Omega\\times I;\\mathbb R)');
    assert.match(styleResults[7].definition.body.tex, /^\\operatorname\{explicitRegion\}/);
    assert.equal(styleResults[8].definition.body.tex, styleResults[9].definition.body.tex);
    assert.equal(styleResults[10].definition.body.tex, '\\mathcal A(x)');
    assert.match(styleResults[11].definition.body.tex, /\\operatorname\{forgetType\}/);
    assert.doesNotMatch(styleResults[11].definition.body.tex, /\\mathcal R/);
    const section = (name: string) => styleResults.find(d => d.name === `LiveVersoStyle.${name}`)!.definition.body
      .args.find((a: any) => a.explicit).expr.tex;
    assert.equal(section('firstCoordinate'), 'f(\\cdot,n)');
    assert.equal(section('secondCoordinate'), 'f(n,\\cdot)');
    for (const name of ['dependentCoordinate', 'diagonal', 'dependentFunction']) {
      assert.ok(section(name).includes('\\mapsto'), `${name} must retain its binder`);
      assert.ok(!section(name).includes('\\cdot'), `${name} is not a one-coordinate section`);
    }
    assert.ok(section('nestedSection').includes('\\mapsto'), 'the outer binder remains explicit');
    assert.ok(section('nestedSection').includes('f(x,\\cdot)'), 'the inner section fixes the outer variable');
    const sectionFormulas = Object.fromEntries(['firstCoordinate', 'secondCoordinate', 'dependentCoordinate', 'diagonal', 'dependentFunction', 'nestedSection'].map(name => [name, section(name)]));
    // Editing a library module must not reimport that very module through the
    // presentation adapter. Its displayed weak form comes from this live buffer.
    const weakFile = path.join(project!, 'AnalysisDefs/Fluids/NavierStokes.lean');
    const weakSource = await fs.readFile(weakFile, 'utf8');
    const weakOffset = weakSource.indexOf('structure SolvesDistributionalNSE ');
    assert.ok(weakOffset >= 0, 'weak equations are a structure');
    const weakDoc = regions(weakSource).filter(r => r.kind === 'declaration' && r.end <= weakOffset).at(-1)!;
    const weak = await worker.render(weakFile, weakSource, 1, weakDoc.end - 1);
    assert.equal(weak.declaration.kind, 'structure');
    assert.deepEqual(weak.declaration.fields.map((f: any) => f.name), ['incompressible', 'momentum']);
    const weakLayout = declarationHtml(weak.declaration);
    assert.ok(!weakLayout.html.includes('<strong>If</strong>'), 'bounded test-function quantifiers occupy a single line');
    const weakFormulas = weakLayout.formulas;
    for (const formula of weakFormulas) assert.doesNotThrow(() => katex.renderToString(formula, { ...mathOptions, throwOnError: true }));
    const momentum = weakFormulas.find(f => f.startsWith('\\int') && f.includes('\\partial_t'))!;
    assert.ok(momentum.startsWith('\\int_{\\Omega\\times I}'));
    assert.ok(weakFormulas.some(f => f.includes('C^{\\infty}_{c}(\\Omega\\times I;')), 'a product domain remains one function argument');
    assert.ok(weakFormulas.every(f => !f.includes('\\operatorname{cyl}')));
    assert.ok(weakFormulas.every(f => !f.includes('ofProdSet')), 'product regions need no coordinate conversion');
    assert.ok(momentum.includes('\\cdot'));
    assert.ok(momentum.includes('\\otimes'));
    assert.ok(momentum.includes('\\rangle_{\\mathrm{HS}}'));
    assert.ok(momentum.includes('\\operatorname{div}_x'));
    assert.ok(momentum.includes('\\mathit{data}'), 'record receivers must remain visible');
    const editedWeak = weakSource.replaceAll('+ ⟪data.f z, φ z⟫_ℝ', '- ⟪data.f z, φ z⟫_ℝ');
    assert.notEqual(editedWeak, weakSource);
    const weakAfter = await worker.render(weakFile, editedWeak, 2, weakDoc.end - 1);
    const editedFormulas = declarationHtml(weakAfter.declaration).formulas;
    assert.notDeepEqual(editedFormulas, weakFormulas, 'the integral must follow an actual unsaved Lean edit');
    assert.ok(editedFormulas.some(f => f.startsWith('\\int') && f.includes(' - f_')));
    // Previously a failed typed Laplacian rule unfolded its implementation and
    // exhausted 200000 heartbeats. Exercise the actual definition at the default
    // budget, including an unsaved edit, without changing the project on disk.
    const energyDoc = regions(weakSource).find(r => r.kind === 'declaration' && r.source.includes('local energy inequality'))!;
    const energyStart = performance.now();
    const energy = await worker.render(weakFile, weakSource, 3, energyDoc.end - 1);
    const energyMs = performance.now() - energyStart;
    const energyFormulas = declarationHtml(energy.declaration).formulas;
    assert.ok(energy.declaration.name.endsWith('.SatisfiesLocalEnergyInequality'));
    assert.ok(energyFormulas.some(f => f.includes('\\Delta_x')));
    assert.ok(energyFormulas.some(f => f.includes('\\partial_t')));
    assert.ok(energyFormulas.some(f => f.includes('\\rangle_{\\mathrm{HS}}')));
    for (const formula of energyFormulas) assert.doesNotThrow(() => katex.renderToString(formula, { ...mathOptions, throwOnError: true }));
    const editedEnergy = weakSource.replace('2 * ν * ∫', '3 * ν * ∫');
    assert.notEqual(editedEnergy, weakSource);
    const editStart = performance.now();
    const energyAfter = await worker.render(weakFile, editedEnergy, 4, energyDoc.end - 1);
    const energyEditMs = performance.now() - editStart;
    assert.notDeepEqual(declarationHtml(energyAfter.declaration).formulas, energyFormulas);
    assert.equal(await fs.readFile(weakFile, 'utf8'), weakSource, 'preview edits never alter the library file');
    await fs.mkdir('test-results', { recursive: true });
    await fs.writeFile('test-results/product-sections.json', JSON.stringify(sectionFormulas, null, 2));
    await fs.writeFile('test-results/local-energy-formulas.json', JSON.stringify({ name: energy.declaration.name,
      formulas: energyFormulas, renderMs: energyMs, unsavedEditMs: energyEditMs, maxHeartbeats: 200000, unsavedStatementChange: true }, null, 2));
    await fs.writeFile('test-results/weak-nse-formulas.json', JSON.stringify({ name: weak.declaration.name, formulas: weakFormulas, unsavedStatementChange: true }, null, 2));
    await fs.writeFile('test-results/ckn-formulas.json', JSON.stringify({ names, counts, total: counts.reduce((a, b) => a + b, 0), unsavedStatementChange: true }, null, 2));
  } finally { worker.dispose(); }
});

test('simple binder restrictions compact generically without moving dependent proofs or other variables', () => {
  const atom = (tex: string): any => ({ kind: 'const', tex });
  const relation = (id: string): any => ({ kind: 'app', tex: '0 < x', fn: { kind: 'const', name: 'LT.lt' },
    args: [{ explicit: true, expr: atom('0') }, { explicit: true, expr: { kind: 'var', id, tex: 'x' } }] });
  const implication: any = { kind: 'forall', isProp: true, dependent: false, type: relation('x1'), body: atom('P(x)') };
  const binder: any = { kind: 'forall', id: 'x1', nameTex: 'x', bindingTex: 'x \\in \\mathbb R', body: implication };
  const render = (type: any) => declarationHtml({ name: 'T', title: 'T', kind: 'theorem', leanType: '', type } as any);
  assert.ok(render(binder).html.includes('binder-with'));
  assert.deepEqual(render(binder).formulas, ['x \\in \\mathbb R', '0 < x', 'P(x)']);
  implication.dependent = true;
  assert.ok(!render(binder).html.includes('binder-with'));
  implication.dependent = false; implication.type = relation('different');
  assert.ok(!render(binder).html.includes('binder-with'));
  const conjunction: any = { kind: 'app', layout: 'sequence', label: 'All hold', fn: { kind: 'const', name: 'And' },
    args: [{ explicit: true, expr: relation('x1') }, { explicit: true, expr: atom('P(x)') }] };
  const exists: any = { kind: 'app', layout: 'binder', label: 'There exist', fn: { kind: 'const', name: 'Exists' },
    args: [{ explicit: true, expr: { ...binder, kind: 'lambda', body: conjunction } }] };
  assert.deepEqual(render(exists).formulas, ['x \\in \\mathbb R', '0 < x', 'P(x)']);
  assert.ok(render(exists).html.includes('binder-with'));
  assert.ok(!render(exists).html.includes('All hold'));
  conjunction.fn.name = 'Or'; conjunction.layout = 'alternatives'; conjunction.label = 'Either';
  assert.ok(!render(exists).html.includes('binder-with'));
  assert.ok(render(exists).html.includes('Either'));
});

test('explicitly typed bounds compact without inventing annotations or reversing relations', () => {
  const variable: any = { kind: 'var', id: 'epsilon', tex: '\\epsilon' };
  const zero: any = { kind: 'app', fn: { kind: 'const', name: 'OfNat.ofNat' }, tex: '0' };
  const body: any = { kind: 'const', tex: 'P' };
  const render = (type: any) => declarationHtml({ name: 'T', title: 'T', kind: 'theorem', leanType: '', type } as any);
  for (const ty of ['\\mathbb R', '\\mathbb N', '\\alpha']) {
    zero.typedTex = `0_{(${ty})}`;
    for (const [relation, forward, backward] of [['LT.lt', '<', '>'], ['GT.gt', '>', '<'], ['LE.le', '\\le', '\\ge'], ['GE.ge', '\\ge', '\\le'], ['Eq', '=', '=']]) {
      for (const reversed of [false, true]) {
        const condition: any = { kind: 'app', fn: { kind: 'const', name: relation }, tex: 'condition',
          args: (reversed ? [zero, variable] : [variable, zero]).map(expr => ({ explicit: true, expr })) };
        const guard: any = { kind: 'forall', isProp: true, dependent: false, type: condition, body };
        const binder: any = { kind: 'forall', id: 'epsilon', nameTex: '\\epsilon', type: { tex: ty },
          bindingTex: `\\epsilon : ${ty}`, body: guard };
        const expected = `\\epsilon ${reversed ? backward : forward} 0_{(${ty})}`;
        assert.deepEqual(render(binder).formulas, [expected, 'P']);
        delete zero.typedTex;
        assert.ok(render(binder).html.includes('binder-with'), 'inferred types remain separate');
        zero.typedTex = `0_{(${ty})}`;
        assert.doesNotThrow(() => katex.renderToString(expected, { throwOnError: true }));
        const exists: any = { kind: 'app', layout: 'binder', label: 'There exist', fn: { name: 'Exists' },
          args: [{ explicit: true, expr: { ...binder, kind: 'lambda', body: { kind: 'app', fn: { name: 'And' },
            args: [condition, body].map(expr => ({ explicit: true, expr })) } } }] };
        assert.deepEqual(render(exists).formulas, [expected, 'P']);
        guard.dependent = true;
        assert.ok(!render(binder).formulas.includes(expected), 'dependent evidence stays explicit');
        guard.dependent = false;
        condition.args.find((a: any) => a.expr === variable).expr = { ...variable, id: 'shadowed' };
        assert.ok(!render(binder).formulas.includes(expected), 'same printed name is not the same variable');
      }
    }
  }
});

test('inheritance shows expandable parent fields separately from additional conditions', () => {
  const expr = (tex: string): any => ({kind: 'const', tex});
  const d: any = {kind: 'structure', name: 'Child', title: 'Child', lhs: 'C', leanType: '', parameters: [],
    parents: [{name: 'Parent', type: expr('P'), componentsTex: '(u)', fields: [
      {name: 'u', nameTex: 'u', type: expr('X'), isProp: false}]}],
    fields: [{name: 'toParent', nameTex: 'toParent', type: expr('P'), parent: true},
      {name: 'positive', type: expr('u > 0'), isProp: true}]};
  const html = declarationHtml(d).html;
  assert.match(html, /Extends/);
  assert.match(html, /<details class="inherited-fields">/);
  assert.match(html, /Additional conditions/);
  assert.doesNotMatch(html, /toParent/);
  assert.ok(html.indexOf('</details>') < html.indexOf('Additional conditions'));
  d.fields[1] = {name: 'v', nameTex: 'v', type: expr('X'), isProp: false};
  assert.match(declarationHtml(d).html, /Additional fields/);
});


test('domain-supplied scopes retain conjunctions and inner quantifier boundaries', () => {
  const atom = (tex: string) => ({ kind: 'const', tex });
  const body = { kind: 'app', layout: 'sequence', label: 'All hold', args: [
    { explicit: true, expr: atom('P(x)') },
    { explicit: true, expr: { kind: 'forall', nameTex: 'y', type: atom('Y'), body: atom('Q(x,y)') } },
  ] };
  const d: any = { name: 'ae', title: 'ae', kind: 'theorem', leanType: '', hasSorry: false,
    type: { kind: 'scope', label: 'For almost every', bindingTex: 'x \\in X\\text{ with respect to }\\mu', body } };
  const { html, formulas } = declarationHtml(d);
  assert.ok(html.indexOf('For almost every') < html.indexOf('All hold'));
  assert.ok(html.indexOf('P(x)') < html.indexOf('For every'));
  assert.equal((html.match(/class="logic-scope"/g) ?? []).length, 2);
  for (const formula of formulas) katex.renderToString(formula, { ...mathOptions, throwOnError: true });
});

test('canonical logical layout controls the HTML instead of backend reconstruction', () => {
  const d: any = { name: 'chain', title: 'Chain', kind: 'theorem', leanType: '',
    type: { kind: 'const', tex: 'legacy', logical: { kind: 'scope', label: 'For every', assumptions: false,
      bindings: [{ bindingTex: 'x \\in X' }], body: { kind: 'group', label: 'All hold', role: 'sequence', children: [
        { kind: 'formula', expr: { kind: 'presentation', tex: 'a \\le b \\le c', sources: [] } },
        { kind: 'formula', expr: { kind: 'const', tex: 'P(x)' } },
      ] } } } };
  const rendered = declarationHtml(d);
  assert.deepEqual(rendered.formulas, ['x \\in X', 'a \\le b \\le c', 'P(x)']);
  assert.equal((rendered.html.match(/class="logic-branch"/g) ?? []).length, 2);
  d.type.logical.kind = 'future-layout';
  assert.throws(() => declarationHtml(d), UnsupportedPresentation);
});
