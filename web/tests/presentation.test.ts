import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import {checkPlan, checkPresentation, presentationOf, projectionRelationshipOf} from '../contract.ts';
import {renderPlan} from '../render.ts';
import {katexRenderer} from '../katex.ts';
import katex from 'katex';

const fixtures = new URL('../../tests/contract/', import.meta.url);
const plans = fs.readdirSync(fixtures).filter(name => /^valid-v[3456].*\.json$/.test(name));
for (const name of plans) test(`compact presentation preserves canonical rendering: ${name}`, () => {
  const full = JSON.parse(fs.readFileSync(new URL(name, fixtures), 'utf8'));
  const before = JSON.stringify(full), compact = presentationOf(full);
  checkPresentation(compact);
  assert.throws(() => checkPlan(compact));
  const options = {renderMath: katexRenderer(katex), interactiveReferences: true,
    resolveLink: target => target.declaration ? '#declaration-' + target.declaration : null};
  assert.deepEqual(renderPlan(compact, options), renderPlan(full, options));
  assert.equal(JSON.stringify(full), before);
  assert.ok(JSON.stringify(compact).length < before.length);
  const originals = checkPlan(full).declarations;
  checkPresentation(compact).declarations.forEach((d, i) => {
    assert.deepEqual(d.source, originals[i].source);
    assert.equal(d.leanType, originals[i].leanType);
    const relationship = projectionRelationshipOf(d);
    if (relationship) assert.equal(relationship.owner, projectionRelationshipOf(originals[i])?.owner);
  });
});

const sample = () => presentationOf(JSON.parse(fs.readFileSync(new URL('valid-v3-parent-reference.json', fixtures), 'utf8')));
test('presentation ingress rejects malformed packets and revalidates previously accepted objects', () => {
  const mutations = [
    p => p.presentationVersion = 2,
    p => p.blocks[0].value.logicalEvidence = {},
    p => delete p.blocks[0].value.contextRows,
    p => p.blocks[0].value.contextRows = [{label: "extra", bindings: [{}]}],
    p => p.coverage.counts.rendered++,
    p => p.blocks[0].value.nodeKey = 'wrong',
    p => p.assets.glyphs = {'ab': 'x'},
    p => p.blocks[0].value.parents[0].type.fragments = [{kind: 'text', tex: 'changed'}],
    p => p.blocks[0].value.parents[0].type.references = ['unbound'],
    p => p.blocks[0].value.parents[0].type.fragments = [{kind: 'reference', target: {id: 'unsafe', declaration: null, bindingId: null, occurrence: null}, children: []}],
  ];
  for (const mutate of mutations) {
    const p = sample(); checkPresentation(p); mutate(p);
    assert.throws(() => checkPresentation(p));
    assert.throws(() => renderPlan(p, {renderMath: katexRenderer(katex)}));
  }
});
test('presentation projection validates canonical evidence before removing it', () => {
  const full = JSON.parse(fs.readFileSync(new URL('valid-v3-parent-reference.json', fixtures), 'utf8'));
  full.blocks[0].value.logicalEvidence.title = 'contradiction';
  assert.throws(() => presentationOf(full), /contradicts/);
});
test('presentation uses shared renderer HTML trust checks', () => {
  const p = sample();
  p.assets.htmlMacros = {'\\unsafe': '\\htmlClass{injected}{x}'};
  assert.throws(() => renderPlan(p, {renderMath: katexRenderer(katex), interactiveReferences: true}), /Untrusted/);
});

test('presentation field identities remain nonempty, unique and tied to displayed fields', () => {
  const mutations = [
    p => p.blocks[0].value.fieldBindingIds.push(''),
    p => p.blocks[0].value.fieldBindingIds.push(p.blocks[0].value.fieldBindingIds[0]),
    p => p.blocks[0].value.fields[0].binderId = 'unlisted/field',
  ];
  for (const mutate of mutations) {
    const p = sample();
    checkPresentation(p);
    mutate(p);
    assert.throws(() => checkPresentation(p), /field binder|Field binder/);
    assert.throws(() => renderPlan(p, {renderMath: katexRenderer(katex)}), /field binder|Field binder/);
  }
});
