import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import {createRequire} from 'node:module';
import {renderPlan} from '../render.ts';
import {katexRenderer} from '../katex.ts';

const require = createRequire(import.meta.url);
const katex = require(process.env.KATEX_MODULE || 'katex');
const read = (mode: string) => JSON.parse(fs.readFileSync(new URL(
  `../../tests/contract/valid-v3-parent-${mode}.json`, import.meta.url), 'utf8'));

test('parent references retain dependent identities and own fields without inherited expansion', () => {
  const plan = read('reference');
  const before = JSON.stringify(plan);
  const {html, trace} = renderPlan(plan, {renderMath: katexRenderer(katex)});
  assert.match(html, /Extends/);
  assert.match(html, /with old fields/);
  assert.match(html, /data-field-id="Child.extra"/);
  assert.match(html, /New fields/);
  assert.match(html, /<p class="parent-heading logic-word">Extends [\s\S]*? with old fields [\s\S]*?<\/p>/);
  assert.match(html, /<p class="structure-fields-label logic-word">New fields<\/p>/);
  assert.match(html, /\.logic-word,[^{]*\{font-family:serif;font-size:1em;font-weight:400;color:inherit\}/);
  assert.doesNotMatch(html, /class="(?:means|logic-label)">(?:Extends|with old fields|New fields)/);
  assert.match(html, /<span class="field-name">extra:<\/span> A condition added by the child\./);
  assert.doesNotMatch(html, /Inherited fields|class="inherited-fields"|data-field-id="Parent\.|katex-error/);
  assert.doesNotMatch(html, /\.structure-parent\{[^}]*background/);
  assert.ok(trace.some(x => x.path === 'block/0/declaration/parent/0/components'));
  assert.ok(!trace.some(x => x.path.includes('/parent/0/field/')));
  assert.equal(plan.blocks[0].value.logicalEvidence.parents[0].fields.length, 2);
  assert.equal(JSON.stringify(plan), before);
});

test('explicit inherited expansion and older packets remain renderable', () => {
  const plan = read('expanded');
  const {html} = renderPlan(plan, {renderMath: katexRenderer(katex)});
  assert.match(html, /Inherited fields/);
  assert.match(html, /<p class="logic-word">Inherited fields<\/p>/);
  assert.match(html, /unknown_condition x/);
  assert.match(html, /data-field-id="Child.extra"/);
  assert.equal(plan.coverage.counts.fallback, 1);
});

test('authored parent receivers render with their original reference identity', () => {
  const plan = JSON.parse(fs.readFileSync(new URL(
    '../../tests/contract/valid-v6-parent-receiver.json', import.meta.url), 'utf8'));
  const declaration = plan.blocks[0].value;
  const receiver = declaration.parents[0].receiver;
  receiver.fragments = [{kind: 'reference', target: {id: '77', declaration: null,
    bindingId: 'receiver/data', occurrence: null}, children: [{kind: 'text', tex: 'data'}]}];
  declaration.logicalEvidence.parents[0].receiver.fragments = structuredClone(receiver.fragments);
  const before = JSON.stringify(plan);
  const {html, trace} = renderPlan(plan, {
    renderMath: katexRenderer(katex), interactiveReferences: true,
  });
  assert.match(html, /class="parent-heading logic-word">Extends [\s\S]*? as [\s\S]*?data-lean-ref="77"/);
  assert.ok(trace.some(event => event.path === 'block/0/declaration/parent/0/receiver'
    && event.tex === 'data'));
  assert.match(html, /receiver\/data/);
  assert.equal(JSON.stringify(plan), before);
});
