#!/usr/bin/env node
/** Run the same checked-in packets through independent Lean/browser decoders. */
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {spawnSync} from 'node:child_process';
import assert from 'node:assert/strict';
import {decodePlan} from '../../web/contract.ts';
import {mutateContractFixture} from '../../web/tests/support/contract-fixtures.ts';
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const native = process.env.LEANPRINT_NATIVE_COMMAND ? JSON.parse(process.env.LEANPRINT_NATIVE_COMMAND)
  : [process.env.LEANPRINT_TEX ?? path.join(root, 'packages/verso/.lake/build/bin/leanprint')];
const read = name => JSON.parse(fs.readFileSync(path.join(root, 'tests/contract', name), 'utf8'));
const base = read('valid-v2.json');
const cases = [1, 2].map(v => ({name: `valid-v${v}`, value: read(`valid-v${v}.json`), valid: true}));
for (const fixture of read('malformed.json')) cases.push({name: fixture.name,
  value: mutateContractFixture(base, fixture.operations), valid: false});
for (const file of ['cases-v3.json', 'cases-v4.json', 'cases-v5.json', 'cases-v6.json'])
  for (const fixture of read(file)) cases.push({name: fixture.name,
    value: mutateContractFixture(read(fixture.base), fixture.operations), valid: fixture.valid});
const scratch = fs.mkdtempSync(path.join(os.tmpdir(), 'leanprint-contract-parity-'));
try {
  for (const fixture of cases) {
    let accepted = true;
    try {decodePlan(fixture.value);} catch {accepted = false;}
    assert.equal(accepted, fixture.valid, `${fixture.name}: browser acceptance`);
    const input = path.join(scratch, 'plan.json');
    fs.writeFileSync(input, JSON.stringify(fixture.value));
    const run = spawnSync(native[0], [...native.slice(1), 'render', input, '--format', 'tex', '--output', path.join(scratch, 'document.tex')], {encoding: 'utf8', timeout: 30000});
    assert.ifError(run.error);
    assert.equal(run.status === 0, fixture.valid, `${fixture.name}: native acceptance\n${run.stderr}\n${run.stdout}`);
    console.log(`PASS ${fixture.name}`);
  }
  console.log(`${cases.length} shared native/browser contract cases passed`);
} finally {fs.rmSync(scratch, {recursive: true, force: true});}
