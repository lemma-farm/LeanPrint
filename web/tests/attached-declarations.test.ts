import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import {createRequire} from 'node:module';
import {decodePlan} from '../contract.ts';
import {declarationsOf} from '../plan.ts';
import {renderPlan, escapeHtml} from '../render.ts';
import {katexRenderer} from '../katex.ts';
import {mutateContractFixture} from './support/contract-fixtures.ts';

const require = createRequire(import.meta.url);
const katex = require(process.env.KATEX_MODULE || 'katex');
const read = (name: string): any => JSON.parse(fs.readFileSync(new URL(`../../tests/contract/${name}`, import.meta.url), 'utf8'));
const fixture = () => read('valid-v5-attached.json');

test('attachments retain distinct declaration references and complete context/source evidence', () => {
  const plan = fixture();
  const block = plan.blocks[0];
  assert.equal(block.kind, 'attachedDeclarations');
  const declarations = declarationsOf(plan);
  assert.equal(declarations.length, 2);
  assert.equal(declarations[0], block.owner);
  assert.equal(declarations[1], block.attachments[0].declaration);
  const before = JSON.stringify(plan);
  const {html, trace} = renderPlan(plan, {renderMath: katexRenderer(katex)});
  assert.equal((html.match(/<h2>/g) ?? []).length, 1);
  assert.match(html, /class="leanprint-declaration attached-declarations"/);
  assert.match(html, /class="declaration-attachments"><section class="leanprint-declaration declaration-attachment"/);
  assert.ok(html.includes(`<h3>${escapeHtml(block.attachments[0].caption)}</h3>`));
  assert.equal((html.match(/<details class="lean-source">/g) ?? []).length, 2);
  for (const declaration of declarations) assert.ok(html.includes(escapeHtml(declaration.source.text)));
  assert.doesNotMatch(html, /class="katex-error/);
  assert.deepEqual(trace.filter(event => event.kind === 'declaration').map(event => event.path),
    ['block/0/owner/declaration', 'block/0/attachment/0/declaration']);
  for (const [index, declaration] of declarations.entries()) {
    const path = index === 0 ? 'block/0/owner/declaration' : 'block/0/attachment/0/declaration';
    const count = declaration.contextRows.reduce((total: number, row: any) => total + row.bindings.length, 0);
    assert.equal(trace.filter(event => event.kind === 'formula' && event.path.startsWith(`${path}/context/`)).length, count);
  }
  const subordinate = html.slice(html.indexOf('<div class="declaration-attachments">'));
  assert.doesNotMatch(subordinate, /class="lean-fallback/);
  const heading = subordinate.slice(0, subordinate.indexOf('</div>'));
  assert.doesNotMatch(heading, /declaration-kind|<h2>|definition/);
  assert.equal(JSON.stringify(plan), before);
});

test('subordinate prose stays inside the main object with its independent context and source', () => {
  const plan = fixture();
  const declaration = plan.blocks[0].attachments[0].declaration;
  declaration.doc += '\n\nAdditional subordinate explanation.';
  declaration.logicalEvidence.doc = declaration.doc;
  const html = renderPlan(plan, {renderMath: katexRenderer(katex)}).html;
  const subordinate = html.slice(html.indexOf('<div class="declaration-attachments">'));
  assert.match(subordinate, /Additional subordinate explanation\./);
  assert.match(subordinate, /class="declaration-context"/);
  assert.match(subordinate, /class="lean-source"/);
});

test('attachment map navigation retains its own occurrence and complete typed target context', () => {
  const plan = fixture();
  const attachment = plan.blocks[0].attachments[0].declaration;
  const events: any[] = [];
  const {html} = renderPlan(plan, {renderMath: katexRenderer(katex), interactiveReferences: true,
    navigationContext: {hostOccurrenceId: 'reader/object', hostRevision: 2},
    resolveLink: (target, context) => {events.push({target, context}); return null;}});
  assert.match(html, /data-lean-ref=/);
  const projection = attachment.logicalEvidence.relationship.projection;
  assert.ok(events.some(event => event.target.declaration === projection
    && event.context.declarationId === attachment.id
    && event.context.occurrenceKey === attachment.occurrenceKey
    && event.context.hostOccurrenceId === 'reader/object'));
  for (const declaration of declarationsOf(plan)) {
    assert.ok(events.some(event => event.context.declarationId === declaration.id
      && event.context.occurrenceKey === declaration.occurrenceKey));
  }
});

for (const entry of read('cases-v5.json')) test(`shared attachment contract: ${entry.name}`, () => {
  const value = mutateContractFixture(read(entry.base), entry.operations);
  if (entry.valid) assert.equal(decodePlan(value), value);
  else {
    let calls = 0;
    assert.throws(() => renderPlan(value, {renderMath: tex => {calls++; return tex;}}));
    assert.equal(calls, 0);
  }
});
