import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import {decodePlan, PlanContractError} from '../contract.ts';
import {checkPlan, declarationsOf, resolvedDeclarationIntroduction, resolvedFieldPresentation} from '../plan.ts';
import {fixturePlan, fixtureFormula} from './support/fixtures.ts';
import {renderPlan} from '../render.ts';
import {mutateContractFixture} from './support/contract-fixtures.ts';
const read = (name: string) => JSON.parse(fs.readFileSync(new URL(`../../tests/contract/${name}`, import.meta.url), 'utf8'));
const base = read('valid-v2.json');
for (const version of [1, 2]) test(`canonical contract v${version} retains input references`, () => {
  const fixture = read(`valid-v${version}.json`);
  assert.equal(decodePlan(fixture), fixture);
  assert.equal(declarationsOf(fixture)[0], fixture.blocks[0].value);
});
for (const fixture of read('malformed.json')) test(`contract rejects ${fixture.name}`, () => {
  const value = mutateContractFixture(base, fixture.operations);
  assert.throws(() => decodePlan(value), PlanContractError);
  assert.throws(() => renderPlan(value, {renderMath: tex => tex}), PlanContractError);
});
test('parameter loss is rejected before any mathematical rendering', () => {
  const value = structuredClone(base); delete value.blocks[0].value.contextRows;
  let calls = 0;
  assert.throws(() => renderPlan(value, {renderMath: tex => {calls++; return tex;}}), /contextRows/);
  assert.equal(calls, 0);
  const valid = renderPlan(base, {renderMath: tex => tex});
  assert.equal(valid.trace.filter(e => e.kind === 'formula' && e.path.includes('/context/')).length, 3);
});
test('validation is not cached by mutable object identity', () => {
  const value = structuredClone(base); decodePlan(value);
  delete value.blocks[0].value.contextRows;
  assert.throws(() => decodePlan(value), /contextRows/);
});

test('checked indexes retain attachment order and references without caching input', () => {
  const value = read('valid-v5-attached.json');
  const block = value.blocks[0];
  const expected = [block.owner, block.attachments[0].declaration];
  const first = checkPlan(value);
  assert.equal(first.plan, value);
  first.declarations.forEach((declaration, i) => assert.equal(declaration, expected[i]));
  assert.equal(first.declarations.length, expected.length);
  first.declarations.reverse();
  const next = checkPlan(value);
  assert.notEqual(next.declarations, first.declarations);
  next.declarations.forEach((declaration, i) => assert.equal(declaration, expected[i]));
  delete block.owner.contextRows;
  assert.throws(() => checkPlan(value), /contextRows/);
});

test('rendering checks its boundary exactly once', () => {
  let schemaReads = 0;
  const value = new Proxy(structuredClone(base), {get(target, key, receiver) {
    if (key === 'schema') schemaReads++;
    return Reflect.get(target, key, receiver);
  }});
  decodePlan(value);
  const once = schemaReads;
  schemaReads = 0;
  renderPlan(value, {renderMath: tex => tex});
  assert.ok(once > 0);
  assert.equal(schemaReads, once);
});

// V3 editorial choices are explicit plan data; the original evidence is retained.
function editorialFixture(): any {
  const value = fixturePlan([{id: 'Editorial.Record', kind: 'structure', signature: {tex: 'OLD'},
    contextRows: [{label: 'Parameters', bindings: [{id: 'X', formula: {tex: 'X : Type'}}]}],
    fields: [{id: 'Editorial.Record.value', name: 'value', doc: 'Original field prose',
      body: {kind: 'formula', expr: {tex: 'X'}}, inlineCandidate: true}]}]);
  value.contractVersion = 3;
  const d = value.blocks[0].value;
  d.introduction = {signature: null, lead: null, label: ''};
  d.fields[0].presentation = {caption: 'Selected caption', description: ''};
  return value;
}
function selectedFormula(d: any, key: string, input: any): any {
  const f = fixtureFormula(input);
  f.nodeKey = `${d.occurrenceKey}/introduction/${key}`;
  return f;
}
test('v3 selects field caption and description without changing retained evidence', () => {
  const value = editorialFixture();
  const d = value.blocks[0].value;
  const before = structuredClone(d.logicalEvidence);
  const {html} = renderPlan(value, {renderMath: tex => `<span>${tex}</span>`});
  assert.match(html, /<h3>Selected caption<\/h3>/);
  assert.doesNotMatch(html, /Original field prose|<p class="field-doc">/);
  assert.deepEqual(d.logicalEvidence, before);
  assert.equal(d.fields[0].doc, 'Original field prose');
  assert.deepEqual(resolvedFieldPresentation(d.fields[0]), {caption: 'Selected caption', description: ''});
  d.fields[0].presentation.description = 'Chosen editorial prose';
  const described = renderPlan(value, {renderMath: tex => tex});
  assert.match(described.html, /Chosen editorial prose/);
  d.fields[0].presentation.caption = '';
  const unnamed = renderPlan(value, {renderMath: tex => tex});
  assert.doesNotMatch(unnamed.html, /<h3>/);
  assert.match(unnamed.html, /Chosen editorial prose/);
  assert.deepEqual(unnamed.trace, described.trace);
  assert.deepEqual(d.logicalEvidence, before);
});
test('v3 renders selected introduction once in context order and retains distinct originals', () => {
  const value = editorialFixture();
  const d = value.blocks[0].value;
  d.introduction = {signature: selectedFormula(d, 'signature', {tex: 'HEADER'}),
    lead: selectedFormula(d, 'lead', {tex: 'LEAD', references: ['X']}), label: 'Selected label'};
  const {html, trace} = renderPlan(value, {renderMath: tex => `<span>${tex}</span>`});
  assert.equal((html.match(/HEADER/g) ?? []).length, 1);
  assert.equal((html.match(/LEAD/g) ?? []).length, 1);
  assert.doesNotMatch(html, />OLD</);
  assert.ok(html.indexOf('HEADER') < html.indexOf('Parameters'));
  assert.ok(html.indexOf('Parameters') < html.indexOf('LEAD'));
  assert.ok(html.indexOf('LEAD') < html.indexOf('Selected label'));
  assert.equal(d.signature.tex, 'OLD');
  assert.equal(d.logicalEvidence.signature.tex, 'OLD');
  assert.deepEqual(trace.filter(e => e.path.includes('/introduction/')).map(e => e.path),
    ['block/0/declaration/introduction/signature', 'block/0/declaration/introduction/lead']);
});
test('v3 accounting follows selected introductory formulas rather than retained signature metadata', () => {
  const value = editorialFixture();
  const d = value.blocks[0].value;
  d.signature = {...d.signature, tex: '', leanFallback: 'retained generated signature'};
  d.logicalEvidence.signature = fixtureFormula({tex: '', leanFallback: 'retained generated signature'});
  assert.equal(decodePlan(value), value);
  d.introduction.signature = selectedFormula(d, 'signature', {tex: '', leanFallback: 'selected generated signature'});
  assert.throws(() => decodePlan(value), /coverage inventory/);
  value.coverage.fallback = value.coverage.rendered;
  value.coverage.rendered = [];
  value.coverage.counts = {...value.coverage.counts, rendered: 0, fallback: 1};
  value.diagnostics.entries = [{severity: 'warning', code: 'presentation.fallback', message: 'Selected fallback',
    selectionKey: d.selectionKey, occurrenceKey: d.occurrenceKey}];
  assert.equal(decodePlan(value), value);
});
for (const [name, mutate] of [
  ['missing introduction', (d: any) => {delete d.introduction;}],
  ['missing field presentation', (d: any) => {delete d.fields[0].presentation;}],
  ['wrong caption type', (d: any) => {d.fields[0].presentation.caption = 3;}],
  ['unknown editorial field', (d: any) => {d.fields[0].presentation.unknown = '';}],
  ['wrong label type', (d: any) => {d.introduction.label = false;}],
  ['blank selected signature', (d: any) => {d.introduction.signature = selectedFormula(d, 'signature', {tex: ''});}],
  ['free introduction reference', (d: any) => {d.introduction.signature = selectedFormula(d, 'signature', {tex: 'Y', references: ['Y']});}],
  ['wrong introduction node key', (d: any) => {d.introduction.signature = selectedFormula(d, 'signature', {tex: 'X'}); d.introduction.signature.nodeKey = 'wrong';}],
] as const) test(`v3 rejects ${name} before rendering`, () => {
  const value = editorialFixture(); mutate(value.blocks[0].value);
  let calls = 0;
  assert.throws(() => renderPlan(value, {renderMath: tex => {calls++; return tex;}}), PlanContractError);
  assert.equal(calls, 0);
});
test('v1/v2 retain historical editorial projection and reject v3-only keys', () => {
  for (const version of [1, 2]) {
    const value = read(`valid-v${version}.json`);
    const d = value.blocks[0].value;
    assert.deepEqual(resolvedDeclarationIntroduction(d), {signature: d.signature, lead: null, label: ''});
    d.introduction = {signature: null, lead: null, label: ''};
    assert.throws(() => decodePlan(value), /unknown contract field/);
  }
  const value = fixturePlan([{id: 'Legacy.Record', kind: 'structure', fields: [
    {id: 'Legacy.Record.x', name: 'x', doc: 'Historical prose', body: {kind: 'formula', expr: {tex: 'X'}}},
  ]}]);
  const field = value.blocks[0].value.fields[0];
  assert.deepEqual(resolvedFieldPresentation(field), {caption: 'x', description: 'Historical prose'});
  assert.match(renderPlan(value, {renderMath: tex => tex}).html, /Historical prose/);
  field.presentation = {caption: 'Changed', description: ''};
  assert.throws(() => decodePlan(value), /unknown contract field/);
});

test('definition introduction precedence is explicit with distinct original signature and lhs', () => {
  const value = fixturePlan([{id: 'Editorial.definition', kind: 'definition', signature: {tex: 'SIGNATURE'},
    displayBody: {kind: 'formula', expr: {tex: 'BODY'}}}]);
  const d = value.blocks[0].value;
  d.logicalEvidence.definition = {lhs: fixtureFormula('LHS'), body: structuredClone(d.logicalEvidence.body),
    presentation: null, isProp: true, resultType: null};
  d.lhs = {...fixtureFormula('LHS'), nodeKey: `${d.occurrenceKey}/lhs`};
  d.isProp = true;
  d.definitionLabel = 'means:';
  assert.deepEqual(resolvedDeclarationIntroduction(d), {signature: d.signature, lead: d.lhs, label: 'means:'});
  const legacy = renderPlan(value, {renderMath: tex => `<span>${tex}</span>`});
  assert.deepEqual(legacy.trace.filter(e => e.path.includes('/introduction/')).map(e => e.tex), ['SIGNATURE', 'LHS']);
  const evidence = structuredClone(d.logicalEvidence);
  value.contractVersion = 3;
  d.introduction = {signature: selectedFormula(d, 'signature', {tex: 'LHS'}), lead: null, label: ''};
  const selected = renderPlan(value, {renderMath: tex => `<span>${tex}</span>`});
  assert.deepEqual(selected.trace.filter(e => e.path.includes('/introduction/')).map(e => e.tex), ['LHS']);
  assert.doesNotMatch(selected.html, />SIGNATURE<|means:/);
  assert.equal((selected.html.match(/>LHS</g) ?? []).length, 1);
  assert.equal(d.signature.tex, 'SIGNATURE');
  assert.deepEqual(d.logicalEvidence, evidence);
});

for (const file of ['cases-v3.json', 'cases-v4.json', 'cases-v6.json'])
for (const fixture of read(file)) test(`shared editorial contract: ${fixture.name}`, () => {
  const value = mutateContractFixture(read(fixture.base), fixture.operations);
  if (fixture.valid) {
    assert.equal(decodePlan(value), value);
    assert.doesNotThrow(() => renderPlan(value, {renderMath: tex => tex}));
  } else {
    assert.throws(() => decodePlan(value), PlanContractError);
    assert.throws(() => renderPlan(value, {renderMath: tex => tex}), PlanContractError);
  }
});
