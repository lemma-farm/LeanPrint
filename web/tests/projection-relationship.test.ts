import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import {createRequire} from 'node:module';
import {decodePlan, projectionRelationshipOf} from '../contract.ts';
import {declarationsOf} from '../plan.ts';
import {renderPlan} from '../render.ts';
import {katexRenderer} from '../katex.ts';

const require = createRequire(import.meta.url);
const katex = require(process.env.KATEX_MODULE || 'katex');
const fixture = () => decodePlan(JSON.parse(fs.readFileSync(
  new URL('../../tests/contract/valid-v4-relationship.json', import.meta.url), 'utf8')));

test('compiler-produced relationship exposes identities without parsing the rendered map', () => {
  const declaration = declarationsOf(fixture())[0];
  const relation = projectionRelationshipOf(declaration)!;
  assert.equal(relation.family, 'CoeOut');
  assert.equal(relation.owner, 'ProjectionCoercionTest.Solution');
  assert.equal(relation.parent, 'ProjectionCoercionTest.Data');
  assert.equal(relation.projection, 'ProjectionCoercionTest.Solution.toData');
  assert.equal(relation.map.tex, 'data');
  assert.equal(relation.sourceType.tex, 'S(n)');
  assert.equal(relation.targetType.tex, 'D(n)');
});

test('real KaTeX displays the selected map while retaining the complete instance source', () => {
  const plan = fixture();
  const before = JSON.stringify(plan);
  const result = renderPlan(plan, {renderMath: katexRenderer(katex)});
  const body = result.html.slice(result.html.indexOf('<body>'));
  const visible = body.replace(/<details\b[\s\S]*?<\/details>/g, '').replace(/<[^>]*>/g, '');
  assert.match(body, /class="katex-display"/);
  assert.doesNotMatch(body, /class="(?:katex-error|lean-fallback)/);
  assert.doesNotMatch(visible, /CoeOut|data\(\)/);
  assert.equal((visible.match(/Underlying structure/g) ?? []).length, 1);
  assert.match(result.html, /instance \{n : Nat\} : CoeOut \(Solution n\) \(Data n\) := ⟨Solution.toData⟩/);
  assert.ok(result.trace.some(e => e.kind === 'formula'
    && e.tex === String.raw`data \colon S(n) \longrightarrow D(n)`));
  assert.equal(JSON.stringify(plan), before);
});

test('map, structure and binder links retain their typed targets and host occurrence', () => {
  const plan = fixture();
  const targets: any[] = [];
  const result = renderPlan(plan, {
    renderMath: katexRenderer(katex), interactiveReferences: true,
    navigationContext: {hostOccurrenceId: 'editor/coercion', hostRevision: 7},
    resolveLink: (target, context) => {targets.push({target, context}); return null;},
  });
  assert.match(result.html, /data-lean-ref=/);
  for (const declaration of ['ProjectionCoercionTest.Solution.toData',
    'ProjectionCoercionTest.Solution', 'ProjectionCoercionTest.Data']) {
    assert.ok(targets.some(item => item.target.declaration === declaration
      && item.context.hostOccurrenceId === 'editor/coercion'
      && item.context.hostRevision === 7));
  }
  const binderId = declarationsOf(plan)[0].context[0].id;
  assert.ok(targets.some(item => item.target.bindingId === binderId));
});
