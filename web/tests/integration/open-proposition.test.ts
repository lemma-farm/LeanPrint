import test from 'node:test';
import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {mkdtempSync, readFileSync, rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join, resolve} from 'node:path';
import katex from 'katex';
import {renderPlan} from '../../render.ts';
import {katexRenderer} from '../../katex.ts';

const root = resolve(import.meta.dirname, '../../..');

test('core-only proposition packets retain displayed definitions, distinct names, macros and navigation', () => {
  const scratch = mkdtempSync(join(tmpdir(), 'leanprint-propositions-'));
  try {
    const output = join(scratch, 'packets.json');
    const environment = JSON.parse(execFileSync('python3', ['scripts/build.py', '--env'],
      {cwd: root, encoding: 'utf8'}));
    execFileSync('lean', ['tests/compiler/OpenPropositionOutput.lean'], {
      cwd: root, encoding: 'utf8', env: {...process.env, LEAN_PATH: environment.LEAN_PATH,
        LEANPRINT_OPEN_PROPOSITION_OUTPUT: output},
    });
    const [definition, shadowed, macro, ordinary] = JSON.parse(readFileSync(output, 'utf8'));
    const options = {renderMath: katexRenderer(katex), interactiveReferences: true};
    const renderedDefinition = renderPlan(definition, options);
    assert.match(renderedDefinition.html, /class="equation-sign"/);
    assert.match(renderedDefinition.html, /<mn>7<\/mn>/);
    assert.equal(renderedDefinition.trace.filter(event => event.equation?.rhs?.tex === '7').length, 1);

    const renderedShadowed = renderPlan(shadowed, options);
    assert.ok(renderedShadowed.trace.some(event => event.tex === 'x = (x)_{1}'));
    assert.match(renderedShadowed.html, /<msub>/);
    const context = shadowed.blocks[0].value.context;
    assert.notEqual(context[0].id, context[1].id);
    assert.ok(renderedShadowed.html.includes(context[0].id));
    assert.ok(renderedShadowed.html.includes(context[1].id));

    // Real KaTeX throws on unknown commands; macro definitions must come from
    // this compiled occurrence, not test-injected renderer settings.
    assert.equal(macro.blocks[0].value.htmlMacros['\\claimNumber'], '7');
    const renderedMacro = renderPlan(macro, options);
    assert.match(renderedMacro.html, /<mn>7<\/mn>/);
    assert.doesNotMatch(renderedMacro.html, /katex-error/);
    assert.throws(() => katex.renderToString(macro.blocks[0].value.displayBody.expr.tex,
      {throwOnError: true}), /Undefined control sequence/);

    const renderedOrdinary = renderPlan(ordinary, options);
    assert.match(renderedOrdinary.html, /data-lean-ref=/);
    assert.match(renderedOrdinary.html, /data-lean-frag=/);
    const binding = ordinary.blocks[0].value.context[0];
    assert.ok(renderedOrdinary.html.includes(binding.id));
  } finally {
    rmSync(scratch, {recursive: true, force: true});
  }
});
