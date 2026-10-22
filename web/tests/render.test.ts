import test from 'node:test';
import assert from 'node:assert/strict';
import {renderPlan as renderCanonicalPlan, referenceTex, declarationsOf as canonicalDeclarationsOf} from '../render.ts';
import {completeFixturePlan} from './support/fixtures.ts';
// These renderer unit tests use shorthand inputs; their boundary is populated
// explicitly here. Contract rejection tests exercise raw packets separately.
const renderPlan = (plan: any, options: any) => renderCanonicalPlan(completeFixturePlan(plan), options);
const declarationsOf = (plan: any) => canonicalDeclarationsOf(completeFixturePlan(plan));

const formula = (tex: string) => ({kind: 'formula', expr: {tex}});
const declaration = (id: string, macros: Record<string, string>) => ({
  id, name: id, kind: 'theorem', title: id, doc: '', leanType: '', hasSorry: false,
  htmlMacros: macros, signature: null, displayBody: {
    kind: 'scope', label: 'For every', continuation: 'satisfying', assumptions: false,
    compactBody: true, joinNextScope: false,
    bindings: [{id: `${id}.x`, formula: {tex: 'x : X'}}], body: formula('\\foo'),
  },
});

test('authored groups and glyphs project without changing canonical formula evidence', () => {
  const a = declaration('A', {});
  const b = declaration('B', {});
  a.displayBody.body = formula('ū');
  b.displayBody.body = formula('2');
  const {html, trace} = renderPlan({schema: 3, contractVersion: 1, title: 'Editorial',
    assets: {htmlMacros: {}, glyphs: {'ū': '\\ensuremath{\\bar{u}}'}},
    blocks: [{kind: 'editorialGroup', id: 'pair', title: 'A pair', note: 'Two related values.',
      children: [{kind: 'declaration', value: a}, {kind: 'declaration', value: b}]}],
    declarations: [a, b]}, {renderMath: tex => `<span>${tex}</span>`});
  assert.match(html, /A pair/);
  assert.match(html, /Two related values/);
  assert.equal((html.match(/class="declaration-heading grouped"/g) ?? []).length, 2);
  assert.match(html, /\\ensuremath\{\\bar\{u\}\}/);
  assert.ok(trace.some(event => event.kind === 'formula' && event.tex === 'ū'));
  assert.equal(trace.filter(event => event.kind === 'declaration').length, 2);
});

test('registered glyphs do not rewrite TeX control words', () => {
  const a = declaration('A', {});
  a.displayBody.body = formula('\\alpha+a+ū');
  const seen: string[] = [];
  renderPlan({schema: 3, contractVersion: 1, title: 'Glyph tokens',
    assets: {htmlMacros: {}, glyphs: {a: '\\bar{a}', 'ū': '\\bar{u}'}},
    blocks: [{kind: 'declaration', value: a}], declarations: [a]},
    {renderMath: tex => { seen.push(tex); return tex; }});
  assert.ok(seen.includes('\\alpha+\\bar{a}+\\bar{u}'));
});

test('glyph projection leaves structured navigation markers and canonical text intact', () => {
  const a = declaration('A', {});
  a.displayBody.body = {kind: 'formula', expr: {tex: 'a', fragments: [
    {kind: 'reference', target: {id: '7', declaration: 'Example.a'},
      children: [{kind: 'text', tex: 'a'}]},
  ]}} as any;
  const seen: string[] = [];
  const {trace} = renderPlan({schema: 3, contractVersion: 1, title: 'Glyph references',
    assets: {htmlMacros: {}, glyphs: {a: '\\bar{a}'}},
    blocks: [{kind: 'declaration', value: a}], declarations: [a]},
    {interactiveReferences: true, renderMath: tex => { seen.push(tex); return tex; }});
  assert.ok(seen.some(tex => tex.includes('\\htmlData{lean-ref=7,lean-frag=0}{\\bar{a}}')));
  assert.ok(!seen.some(tex => tex.includes('\\htmlD\\bar{a}t')));
  assert.ok(trace.some(event => event.kind === 'formula' && event.tex === 'a'));
});

test('authored prose math uses the same glyph projection as formulas', () => {
  const a = declaration('A', {});
  const seen: string[] = [];
  renderPlan({schema: 3, contractVersion: 1, title: 'Prose glyph',
    assets: {htmlMacros: {}, glyphs: {'ū': '\\bar{u}'}},
    blocks: [{kind: 'paragraph', text: 'Let $ū$ be fixed.'},
      {kind: 'declaration', value: a}], declarations: [a]},
    {renderMath: tex => { seen.push(tex); return tex; }});
  assert.ok(seen.includes('\\bar{u}'));
});

test('per-declaration macros and planned compact layout never leak', () => {
  const a = declaration('A', {'\\foo': 'a'});
  const b = declaration('B', {});
  const seen: string[] = [];
  const {html, trace} = renderPlan({schema: 3, contractVersion: 1, title: 'Scope',
    assets: {htmlMacros: {'\\foo': 'b'}},
    blocks: [{kind: 'declaration', value: a}, {kind: 'declaration', value: b}],
    declarations: [a, b]}, {
    renderMath: (tex, _display, macros) => {
      if (tex === '\\foo') {
        seen.push(macros['\\foo']);
        macros['\\foo'] = 'mutated by KaTeX';
      }
      return `<span>${tex}</span>`;
    },
  });
  assert.deepEqual(seen, ['a', 'b']);
  assert.equal((html.match(/class="logic-scope compact-body"/g) ?? []).length, 2);
  assert.equal(trace.filter(event => event.kind === 'scope').length, 2);
  assert.ok(html.includes('satisfying'));
});

test('joined logical scopes retain a visible clause separator', () => {
  const d = declaration('Joined', {});
  d.displayBody.joinNextScope = true;
  d.displayBody.continuation = '';
  d.displayBody.body = {
    kind: 'scope', label: 'For every', continuation: '', assumptions: false,
    compactBody: false, joinNextScope: false,
    bindings: [{id: 'Joined.y', formula: {tex: 'y : Y'}}], body: formula('y = y'),
  } as any;
  const {html} = renderPlan({schema: 3, contractVersion: 1, title: 'Joined',
    assets: {htmlMacros: {}}, blocks: [{kind: 'declaration', value: d}],
    declarations: [d]}, {renderMath: tex => `<span>${tex}</span>`});
  assert.match(html, /<span class="scope-separator">;<\/span>/);
  assert.equal((html.match(/class="scope-separator"/g) ?? []).length, 1);
  assert.match(html, /class="logic-word">for every<\/span>/);
});

test('joined quantified condition introductions flow without altering authored labels', () => {
  const d = declaration('Moments', {});
  d.displayBody.label = 'There exists';
  d.displayBody.continuation = 'such that';
  d.displayBody.compactBody = false;
  d.displayBody.joinNextScope = true;
  d.displayBody.body = {
    kind: 'scope', label: 'For every', continuation: 'the following hold', assumptions: false,
    compactBody: false, joinNextScope: false,
    bindings: [{id: 'Moments.y', formula: {tex: 'y : Y'}}],
    body: {kind: 'group', role: 'sequence', label: '', children: [formula('A(y)'), formula('B(y)')]},
  } as any;
  const plan = completeFixturePlan({schema: 3, contractVersion: 1, title: 'Moments',
    assets: {htmlMacros: {}}, blocks: [{kind: 'declaration', value: d}], declarations: [d]});
  const before = JSON.stringify(plan);
  const {html, trace} = renderCanonicalPlan(plan, {renderMath: tex => `<span>${tex}</span>`});
  assert.match(html, /such that<\/span><\/p>[\s\S]*?class="logic-word">for every<\/span>/);
  assert.match(html, /y : Y<\/span><span class="scope-separator">,<\/span> <span class="logic-continuation">the following hold<\/span><span class="scope-separator">:<\/span>/);
  assert.doesNotMatch(html, /such that<\/span><span class="scope-separator">;/);
  assert.equal((html.match(/the following hold/g) ?? []).length, 1);
  assert.equal(trace.filter(event => event.kind === 'scope')[1].label, 'For every');
  assert.equal(JSON.stringify(plan), before);
  (d.displayBody.body as any).label = 'NASA convention';
  const custom = renderPlan(plan, {renderMath: tex => `<span>${tex}</span>`}).html;
  assert.match(custom, /class="logic-word">NASA convention<\/span>/);
});

test('standalone sequence continuations end with a colon without inventing a connective', () => {
  const d = declaration('Conditions', {});
  d.displayBody.compactBody = false;
  d.displayBody.continuation = 'the following hold';
  d.displayBody.body = {kind: 'group', role: 'sequence', label: '',
    children: [formula('P(x)'), formula('Q(x)')]} as any;
  const render = () => renderPlan({schema: 3, contractVersion: 1, title: 'Conditions',
    assets: {htmlMacros: {}}, blocks: [{kind: 'declaration', value: d}], declarations: [d]},
    {renderMath: tex => `<span>${tex}</span>`});
  const universal = render();
  assert.match(universal.html, /class="logic-continuation">the following hold<\/span><span class="scope-separator">:<\/span>/);
  assert.equal((universal.html.match(/class="scope-separator"/g) ?? []).length, 1);
  assert.equal(universal.trace.find(event => event.kind === 'scope')?.continuation, 'the following hold');
  d.displayBody.label = 'Consists of';
  d.displayBody.continuation = 'such that the following hold';
  const comprehension = render().html;
  assert.match(comprehension, /x : X<\/span> <span class="logic-continuation">such that the following hold<\/span><span class="scope-separator">:<\/span>/);
  assert.equal((comprehension.match(/class="scope-separator"/g) ?? []).length, 1);
  d.displayBody.continuation = '';
  (d.displayBody.body as any).label = 'Both separately';
  const separate = render().html;
  assert.doesNotMatch(separate, /class="scope-separator"/);
  assert.match(separate, /class="logic-label">Both separately<\/div>/);
});

test('unresolved formula requires explicit source fallback and escapes it', () => {
  const d = declaration('Fallback', {});
  d.displayBody.body = {kind: 'formula', expr: {tex: '', leanFallback: '<script>alert(1)</script> & Ω',
    fragments: [{kind: 'reference', target: {id: '1_2', declaration: 'A&"B'}, children: []}]}} as any;
  const plan = {schema: 3, contractVersion: 1, title: 'Fallback', assets: {htmlMacros: {}},
    blocks: [{kind: 'declaration', value: d}], declarations: [d]};
  const result = renderPlan(plan, {renderMath: tex => {
    if (!tex) throw new Error('KaTeX called for fallback');
    return `<span>${tex}</span>`;
  }});
  assert.ok(result.html.includes('&lt;script&gt;alert(1)&lt;/script&gt; &amp; Ω'));
  assert.ok(!result.html.includes('<script>'));
  assert.ok(result.html.includes('data-math-fragments='));
  assert.ok(result.html.includes('A&amp;\\&quot;B') || result.html.includes('A&amp;\&quot;B'));
  d.displayBody.body = formula('');
  assert.throws(() => renderPlan(plan, {renderMath: () => ''}), /unresolved mathematical presentation/);
  d.displayBody.body = formula('\\LeanCode{opaque}');
  const macroPlan = {...plan, assets: {htmlMacros: {'\\LeanCode': '\\mathrm{#1}'}}};
  const macrosSeen: Record<string, string>[] = [];
  renderPlan(macroPlan, {renderMath: (_tex, _display, macros) => {
    macrosSeen.push(macros);
    return '<span>opaque</span>';
  }});
  assert.ok(macrosSeen.some(macros => macros['\\LeanCode'] === '\\mathrm{#1}'));
});

test('identical glyphs keep distinct explicit navigation identities', () => {
  const fragment = (id: string) => [{kind: 'reference', target: {id, declaration: `D.${id}`},
    children: [{kind: 'text', tex: 'x'}]}];
  const d = declaration('Navigation', {});
  d.displayBody.body = {kind: 'group', role: 'sequence', label: '', children: [
    {kind: 'formula', expr: {tex: 'x', fragments: fragment('1_1')}},
    {kind: 'formula', expr: {tex: 'x', fragments: fragment('2_2')}},
  ]} as any;
  const seen: [string, string[]][] = [];
  renderPlan({schema: 3, contractVersion: 1, title: 'Navigation', assets: {htmlMacros: {}},
    blocks: [{kind: 'declaration', value: d}], declarations: [d]}, {
    interactiveReferences: true,
    renderMath: (tex, _display, _macros, allowed) => {
      if (tex.includes('htmlData')) seen.push([tex, [...(allowed ?? [])]]);
      return `<span>${tex}</span>`;
    },
  });
  assert.deepEqual(seen.map(x => x[1]), [['1_1'], ['2_2']]);
  assert.ok(seen[0][0].includes('lean-ref=1_1,lean-frag=0'));
  assert.ok(seen[1][0].includes('lean-ref=2_2,lean-frag=0'));
  assert.throws(() => referenceTex(fragment('unsafe}')), /Invalid structured reference ID/);
});

test('nested-expression groups stop ancestor references without hiding child references', () => {
  const fragments = [{kind: 'reference', target: {id: '102', declaration: 'Demo.f'}, children: [
    {kind: 'text', tex: 'f('},
    {kind: 'group', children: [{kind: 'text', tex: '1'}]},
    {kind: 'text', tex: ')+'},
    {kind: 'group', children: [{kind: 'reference',
      target: {id: '120', declaration: null, bindingId: 'binder/x'},
      children: [{kind: 'text', tex: 'x'}]}]},
  ]}];
  const result = referenceTex(fragments);
  assert.equal(result.plain, 'f(1)+x');
  assert.equal(result.hasStop, true);
  assert.ok(result.tex.includes('htmlData{lean-stop=1}{1}'));
  assert.ok(result.tex.includes('htmlData{lean-ref=120,lean-frag=1}{x}'));
  assert.throws(() => referenceTex([{kind: 'text', tex: '\\htmlData{lean-ref=102}{x}'}]),
    /Untrusted HTML annotation/);
});

test('interactive references reject HTML annotations smuggled through macro assets', () => {
  const d = declaration('Macro', {});
  const renderMath = (tex: string) => `<span>${tex}</span>`;
  const plan = {schema: 3, contractVersion: 1, title: 'Macro',
    assets: {htmlMacros: {'\\bad': '\\htmlData{lean-ref=102}{x}'}},
    blocks: [{kind: 'declaration', value: d}], declarations: [d]};
  assert.throws(() => renderPlan(plan, {renderMath, interactiveReferences: true}),
    /Untrusted HTML annotation in KaTeX macro/);
  renderPlan(plan, {renderMath, interactiveReferences: false});
  plan.assets.htmlMacros = {};
  (d as any).htmlMacros = {'\\bad': '\\htmlData{lean-ref=102}{x}'};
  assert.throws(() => renderPlan(plan, {renderMath, interactiveReferences: true}),
    /Untrusted HTML annotation in declaration KaTeX macro/);
});

test('links are resolved per render instance from typed targets, with no default destination', () => {
  const d = declaration('Links', {});
  (d as any).occurrenceKey = 'document/0/Links';
  d.displayBody.body = {kind: 'formula', expr: {tex: 'x', nodeKey: 'formula/1',
    fragments: [{kind: 'reference', target: {id: '7', declaration: null,
      bindingId: 'binder/x', occurrence: null}, children: [{kind: 'text', tex: 'x'}]}]}} as any;
  const plan = {schema: 3, contractVersion: 1, title: 'Links', assets: {htmlMacros: {}},
    blocks: [{kind: 'declaration', value: d}], declarations: [d]};
  const seen: {tex: string; hrefs: string[]}[] = [];
  const renderMath = (tex: string, _display: boolean, _macros: Record<string, string>,
    _ids?: ReadonlySet<string>, _stop?: boolean, hrefs?: ReadonlySet<string>) => {
    seen.push({tex, hrefs: [...(hrefs ?? [])]}); return '<span>x</span>';
  };
  renderPlan(plan, {renderMath, interactiveReferences: true});
  assert.ok(seen.at(-1)?.tex.includes('htmlData{lean-ref=7,lean-frag=0}'));
  assert.ok(!seen.at(-1)?.tex.includes('\\href'));
  const contexts: unknown[] = [];
  renderPlan(plan, {renderMath, resolveLink: (target, context) => {
    assert.equal(target.bindingId, 'binder/x'); contexts.push(context); return '/one#x';
  }});
  assert.deepEqual(seen.at(-1)?.hrefs, ['/one#x']);
  assert.ok(seen.at(-1)?.tex.includes('\\href{/one#x}'));
  renderPlan(plan, {renderMath, resolveLink: () => '/two#x'});
  assert.deepEqual(seen.at(-1)?.hrefs, ['/two#x']);
  assert.equal((contexts[0] as any).occurrenceKey, 'document/0/Links');
  assert.equal((contexts[0] as any).formulaNodeKey, 'document/0/Links/displayBody/body/expr');
  assert.throws(() => renderPlan(plan, {renderMath, resolveLink: () => 'javascript:alert(1)'}), /unsafe href/);
});

test('nested linked references keep parent-owned text linked without nested anchors', () => {
  const child = (tex: string) => ({kind: 'reference', target: {id: '2', declaration: 'Example.x'},
    children: [{kind: 'text', tex}]});
  const outer = [{kind: 'reference', target: {id: '1', declaration: 'Eq'},
    children: [child('x'), {kind: 'text', tex: '='}, child('x')]}];
  const result = referenceTex(outer, target => `/${target.id}`);
  assert.equal(result.plain, 'x=x');
  assert.deepEqual([...result.hrefs].sort(), ['/1', '/2']);
  assert.ok(result.tex.includes('\\href{/1}{=}'));
  assert.ok(result.tex.includes('\\href{/2}{\\htmlData{lean-ref=2,lean-frag=1}{x}}'));
  assert.ok(!result.tex.includes('\\href{/1}{\\htmlData{lean-ref=1,lean-frag=0}'));
});

test('same semantic ID with distinct typed occurrences receives distinct fragment markers and links', () => {
  const ref = (occurrence: number) => ({kind: 'reference',
    target: {id: '42', declaration: 'Example.same', occurrence},
    children: [{kind: 'text', tex: 'x'}]});
  const fragments = [ref(1), {kind: 'text', tex: '='}, ref(2)];
  const seen: number[] = [];
  const result = referenceTex(fragments, target => {
    seen.push(target.occurrence!);
    return `/same/${target.occurrence}`;
  });
  assert.deepEqual(seen, [1, 2]);
  assert.deepEqual([...result.markers], [['0', '42'], ['1', '42']]);
  assert.ok(result.tex.includes('\\href{/same/1}{\\htmlData{lean-ref=42,lean-frag=0}{x}}'));
  assert.ok(result.tex.includes('\\href{/same/2}{\\htmlData{lean-ref=42,lean-frag=1}{x}}'));
});

test('occurrence keys distinguish repeated declaration IDs and mixed equations keep source fallback', () => {
  const first = declaration('Repeated', {});
  const second = declaration('Repeated', {});
  (first as any).occurrenceKey = 'document/0/Repeated';
  (second as any).occurrenceKey = 'document/1/Repeated';
  second.displayBody.body = {kind: 'formula', expr: {
    tex: 'f(x) := \\PrintUnsupported{Opaque}', leanFallback: null,
    equation: {lhs: {tex: 'f(x)', leanFallback: null},
      rhs: {tex: '\\PrintUnsupported{Opaque}', leanFallback: 'opaqueGeneratedLean'}},
  }} as any;
  const seen: string[] = [];
  const {html, trace} = renderPlan({schema: 3, contractVersion: 1, title: 'Repeated',
    assets: {htmlMacros: {}},
    blocks: [{kind: 'declaration', value: first}, {kind: 'declaration', value: second}],
    declarations: [first, second]}, {
    renderMath: tex => {seen.push(tex); return `<span>${tex}</span>`;},
  });
  assert.ok(html.includes('id="decl-document/0/Repeated"'));
  assert.ok(html.includes('id="decl-document/1/Repeated"'));
  assert.ok(html.includes('opaqueGeneratedLean'));
  assert.ok(!seen.includes('f(x) := \\PrintUnsupported{Opaque}'));
  assert.ok(seen.includes('f(x)'));
  assert.deepEqual(trace.filter(e => e.kind === 'declaration').map(e => e.occurrenceKey),
    ['document/0/Repeated', 'document/1/Repeated']);
  assert.equal(trace.filter(e => e.kind === 'formula' && e.equation).length, 1);
});

test('escaped display delimiters stay prose while explicit inline math is typeset', () => {
  const d = declaration('Prose', {});
  (d as any).doc = 'Plain $x^2$ and `name` plus escaped \\$$x$$.';
  const seen: string[] = [];
  const {html} = renderPlan({schema: 3, contractVersion: 1, title: 'Prose', assets: {htmlMacros: {}},
    blocks: [{kind: 'declaration', value: d}], declarations: [d]}, {
    renderMath: tex => { seen.push(tex); return `<span class="math-token">${tex}</span>`; },
  });
  assert.deepEqual(seen.filter(tex => tex === 'x^2' || tex === 'x'), ['x^2']);
  assert.ok(html.includes('escaped \\$$x$$.'));
});

test('documentation emphasis preserves nested code, mathematical rendering and escaping', () => {
  const d = declaration('Documentation', {});
  d.doc = '**Coarse ellipticity `P3`** with **$x > 0$**; `<script>**literal**</script>`.';
  const original = d.doc;
  const {html} = renderPlan({schema: 3, contractVersion: 1, title: 'Documentation', assets: {htmlMacros: {}},
    blocks: [{kind: 'declaration', value: d}], declarations: [d]}, {
    renderMath: tex => `<span class="math-token">${tex}</span>`,
  });
  assert.ok(html.includes('<strong>Coarse ellipticity <code>P3</code></strong>'));
  assert.ok(html.includes('<strong><span class="math-token">x > 0</span></strong>'));
  assert.ok(html.includes('<code>&lt;script&gt;**literal**&lt;/script&gt;</code>'));
  assert.equal(d.doc, original);
});

test('unsupported plan contract versions fail before projection', () => {
  const d = declaration('Version', {});
  assert.throws(() => renderPlan({schema: 3, contractVersion: 7, title: 'Version',
    assets: {htmlMacros: {}}, blocks: [{kind: 'declaration', value: d}], declarations: [d]},
    {renderMath: tex => tex}), /contract version/);
  assert.throws(() => renderPlan({schema: 3, title: 'Version',
    assets: {htmlMacros: {}}, blocks: [{kind: 'declaration', value: d}], declarations: [d]},
    {renderMath: tex => tex}), /contract version/);
});

test('contract v2 indexes nested block declarations by reference without serializing them', () => {
  const a = declaration('Nested.A', {});
  const b = declaration('Nested.B', {});
  const plan = {schema: 3, contractVersion: 2, title: 'Nested', assets: {htmlMacros: {}},
    blocks: [{kind: 'section', title: 'Section', level: 1, children: [
      {kind: 'declaration', value: a},
      {kind: 'inclusion', id: 'included', children: [{kind: 'declaration', value: b}]},
    ]}]};
  const index = declarationsOf(plan);
  assert.equal(index[0], a);
  assert.equal(index[1], b);
  const {trace} = renderPlan(plan, {renderMath: tex => `<span>${tex}</span>`});
  assert.deepEqual(trace.filter(event => event.kind === 'declaration').map(event => event.path),
    ['block/0/child/0/declaration', 'block/0/child/1/child/0/declaration']);
  assert.throws(() => declarationsOf({...plan, declarations: [a, b]}),
    /must not serialize a duplicate declaration index/);
});

test('contract v1 rejects a contradictory flat index even when counts match', () => {
  const a = declaration('Legacy.A', {});
  const block = {kind: 'declaration', value: a};
  const base = {schema: 3, contractVersion: 1, title: 'Legacy',
    assets: {htmlMacros: {}}, blocks: [block]};
  const reordered = Object.fromEntries(Object.entries(a).reverse());
  assert.equal(declarationsOf({...base, declarations: [reordered]})[0], a);
  assert.throws(() => declarationsOf({...base, declarations: [{...a, title: 'Wrong title'}]}),
    /contradicts ordered blocks/);
});

test('theorem context precedes an assumption with canonical premise order and no summary duplicate', () => {
  const d = declaration('Assumption', {});
  (d as any).contextRows = [{label: 'Parameters', bindings: [
    {id: 'decl/z', formula: {tex: 'z : Z'}}]}];
  (d as any).displayBody = {kind: 'assumption', label: 'If',
    bindings: [{id: 'proof/premise', formula: {tex: 'RAW quantified summary'}}],
    premises: [{kind: 'scope', label: 'For every', continuation: '', bindings: [
      {id: 'decl/x', formula: {tex: 'x : X'}}], compactBody: false, joinNextScope: false,
      body: {kind: 'formula', expr: {tex: 'P(x)'}}}],
    continuation: 'then', body: {kind: 'formula', expr: {tex: 'Q'}}};
  const seen: string[] = [];
  const {html, trace} = renderPlan({schema: 3, contractVersion: 1, title: 'Assumption',
    assets: {htmlMacros: {}}, blocks: [{kind: 'declaration', value: d}], declarations: [d]},
  {renderMath: tex => {seen.push(tex); return `<span class="test-math">${tex}</span>`;}});
  assert.deepEqual(seen, ['z : Z', 'x : X', 'P(x)', 'Q']);
  assert.ok(html.indexOf('<div class="declaration-context"')
    < html.indexOf('<section class="logic-assumption"'));
  assert.ok(html.indexOf('For every') < html.indexOf('then'));
  assert.ok(!html.includes('RAW quantified summary'));
  assert.deepEqual(trace.filter(e => e.kind === 'assumption').map(e => ({path: e.path,
    binderIds: e.binderIds})), [{path: 'block/0/declaration/displayBody',
    binderIds: ['proof/premise']}]);
  assert.equal(trace[1].path, 'block/0/declaration/context/0/binding/0');
});

test('fallback fragment stays inside its surrounding math expression', () => {
  const d = declaration('Fraction', {});
  const expr = {tex: '\\frac{\\texttt{mystery x}}{2}', fragments: [
    {kind: 'text', tex: '\\frac{'},
    {kind: 'group', children: [{kind: 'fallback', tex: '\\texttt{mystery x}',
      generatedLean: 'mystery x'}]},
    {kind: 'text', tex: '}{2}'},
  ]};
  (d as any).displayBody = {kind: 'formula', expr};
  const seen: string[] = [];
  renderPlan({schema: 3, contractVersion: 1, title: 'Fraction', assets: {htmlMacros: {}},
    blocks: [{kind: 'declaration', value: d}], declarations: [d]},
  {interactiveReferences: true, renderMath: tex => {seen.push(tex); return '<span>math</span>';}});
  assert.equal(seen.length, 1);
  assert.ok(seen[0].startsWith('\\frac{'));
  assert.ok(seen[0].includes('\\htmlData{lean-stop=1}{\\texttt{mystery x}}'));
  assert.ok(seen[0].endsWith('}{2}'));
});


test('compact quantified sentences punctuate the binder but not an explicit connective', () => {
  const d = declaration('Compact', {});
  const render = () => renderPlan({schema: 3, contractVersion: 1, title: 'Grammar',
    assets: {htmlMacros: {}}, blocks: [{kind: 'declaration', value: d}], declarations: [d]},
    {renderMath: (tex: string) => `<span>${tex}</span>`}).html;
  d.displayBody.continuation = '';
  const sentence = render();
  assert.match(sentence, /<span>x : X<\/span><span class="scope-separator">,</);
  d.displayBody.continuation = 'such that';
  const continued = render();
  assert.match(continued, /<span>x : X<\/span> <span class="logic-continuation">such that<\/span>/);
  assert.doesNotMatch(continued, /class="scope-separator"/);
});
