import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import {decodePlan, PlanContractError} from './contract.ts';
import {declarationsOf} from './plan.ts';
import {renderPlan} from './render.ts';
import {mutateContractFixture} from './test_contract_fixtures.ts';
const read = (name: string) => JSON.parse(fs.readFileSync(new URL(`../tests/contract/${name}`, import.meta.url), 'utf8'));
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
