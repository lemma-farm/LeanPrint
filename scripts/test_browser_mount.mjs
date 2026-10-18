/** Real Chromium acceptance checks for reusable declaration mounting.
 * Uses existing Playwright/esbuild/KaTeX installations; no runtime dependency
 * is added. Set PLAYWRIGHT_MODULE, ESBUILD_MODULE and KATEX_MODULE as needed.
 */
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {createRequire} from 'node:module';
import {spawnSync} from 'node:child_process';

const root = path.resolve(import.meta.dirname, '..');
const require = createRequire(path.join(root, 'web/package.json'));
let chromium;
try { ({chromium} = require(process.env.PLAYWRIGHT_MODULE || 'playwright')); }
catch { throw new Error('Set PLAYWRIGHT_MODULE to an existing Playwright installation'); }
const scratch = fs.mkdtempSync(path.join(os.tmpdir(), 'leanprint-browser-mount-'));
let browser;
try {
  const bundle = path.join(scratch, 'runtime.js');
  const build = spawnSync(process.execPath, [path.join(root, 'scripts/build_browser_runtime.mjs'), bundle],
    {env: process.env, encoding: 'utf8'});
  if (build.status !== 0) throw new Error(build.stderr || build.stdout);
  // The independently specified fixture is shared with contract tests.
  const {fixturePlan} = await import('../web/test_fixtures.ts');
  const attachedPlan = JSON.parse(fs.readFileSync(path.join(root,
    'tests/contract/valid-v5-attached.json'), 'utf8'));
  const relationship = JSON.parse(fs.readFileSync(path.join(root,
    'tests/contract/valid-v4-relationship.json'), 'utf8'));
  const plan = fixturePlan([{id: 'Example.sameLemma', leanType: 'x = x', displayBody: {
    kind: 'formula', expr: {tex: 'x', fragments: [{kind: 'reference', target: {
      id: '7', declaration: 'Example.target', bindingId: null, occurrence: 3},
      children: [{kind: 'text', tex: 'x'}]}]},
  }}]);
  const structure = fixturePlan([{id: 'Example.Struct', kind: 'structure', fields: [
    {id: 'Example.Struct.value', name: 'value', body: {kind: 'formula', expr: {tex: 'x : X'}}, inlineCandidate: true},
    {id: 'Example.Struct.positivePartSubsolution', name: 'positivePartSubsolution',
      doc: 'The positive part is a subsolution.', body: {kind: 'formula', expr: {tex: 'P(u)'}}},
  ]}]);
  // The two conditions of CKN.singularSet exercise short-display alignment
  // and access to both ends of a wide formula in a narrow host.
  const conditionTex = [String.raw`z \in \Omega\times I`,
    String.raw`\mathop{\neg} \exists U : \operatorname{Open}(\mathbb R^{3}\times\mathbb R),\ z \in U \wedge \exists \gamma : \mathbb R_{\geq0},\ 0 < \gamma \wedge \gamma \leq 1 \wedge \|u\|_{C^{\gamma}_{\mathrm{ae}}(U)} < \infty`];
  const conditions = [false, true].map(references => fixturePlan([{id: 'Example.Conditions', displayBody: {
    kind: 'group', role: 'sequence', label: 'The following hold',
    children: conditionTex.map((tex, i) => ({kind: 'formula', expr: {tex,
      fragments: references ? [{kind: 'reference', target: {id: String(7 + i), declaration: 'Example.target'},
        children: [{kind: 'text', tex}]}] : []}})),
  }}]));
  const compact = fixturePlan([{id: 'Example.nonnegative', displayBody: {
    kind: 'scope', label: 'For every', bindings: [{id:'x', formula:{tex:'x \\in \\mathbb R'}}],
    compactBody:true, body:{kind:'formula', expr:{tex:'x^2 \\geq 0', fragments:[
      {kind:'reference', target:{id:'91',declaration:'Example.square'}, children:[
        {kind:'reference',target:{id:'92',declaration:null,bindingId:'x'},children:[{kind:'text',tex:'x'}]},
        {kind:'text',tex:'^2'}]}, {kind:'text',tex:' \\geq 0'}]}}
  }}]);
  browser = await chromium.launch({headless: true, executablePath: process.env.PLAYWRIGHT_EXECUTABLE, args: ['--no-sandbox']});
  const page = await browser.newPage({viewport: {width: 900, height: 700}});
  const pageErrors = [];
  page.on('pageerror', error => pageErrors.push(String(error)));
  await page.setContent('<div id="a"></div><div id="b"></div><div id="old"></div>');
  await page.addScriptTag({path: bundle});
  const report = await page.evaluate(({plan, structure, conditions, relationship, attachedPlan, compact}) => {
    let checks = 0;
    const check = (value, message) => { if (!value) throw new Error(message); checks++; };
    const runtime = window.LeanPrintRuntime;
    const events = [];
    const callbacks = name => ({
      resolveLink: (target, context) => { events.push({kind: 'resolve', name, target, context}); return null; },
      onPreview: (target, context) => events.push({kind: 'preview', name, target, context}),
      onActivate: (target, context) => events.push({kind: 'activate', name, target, context}),
    });
    let schemaReads = 0;
    const counted = new Proxy(plan, {get(target, key, receiver) {
      if (key === 'schema') schemaReads++;
      return Reflect.get(target, key, receiver);
    }});
    runtime.declarationsOf(counted);
    const oneValidation = schemaReads;
    schemaReads = 0;
    const a = runtime.mountDeclaration(document.querySelector('#a'),
      {occurrenceId: 'editor/a', revision: 1, plan: counted}, callbacks('a'));
    check(oneValidation > 0 && schemaReads === oneValidation,
      'mount validates once instead of repeating validation in projection');
    const b = runtime.mountDeclaration(document.querySelector('#b'),
      {occurrenceId: 'reader/b', revision: 1, plan}, callbacks('b'));
    const rootA = a.root;
    const rootB = b.root;
    const details = rootA.querySelector('details');
    details.open = true;
    const marker = rootA.querySelector('[data-lean-ref]');
    marker.focus();
    const text = rootA.querySelector('h2').firstChild;
    const selection = getSelection();
    selection.setBaseAndExtent(text, 0, text, Math.min(3, text.length));
    const selectedText = selection.toString();
    const selectionAnchor = selection.anchorNode;
    check(document.querySelector('#a').shadowRoot.activeElement === marker, 'reference keyboard focus');
    // Same semantic declaration, two host occurrences and independent callbacks.
    marker.dispatchEvent(new MouseEvent('click', {bubbles: true}));
    rootB.querySelector('[data-lean-ref]').dispatchEvent(new MouseEvent('click', {bubbles: true}));
    const clicks = events.filter(event => event.kind === 'activate');
    check(clicks.length === 2 && clicks[0].name === 'a' && clicks[1].name === 'b', 'isolated activation callbacks');
    check(clicks[0].context.hostOccurrenceId === 'editor/a'
      && clicks[1].context.hostOccurrenceId === 'reader/b', 'host occurrence navigation context');
    check(clicks.every(event => event.context.declarationId === plan.blocks[0].value.id
      && event.context.occurrenceKey === plan.blocks[0].value.occurrenceKey
      && event.target.declaration === 'Example.target'), 'semantic context retained');
    check(events.filter(event => event.kind === 'resolve').every(event =>
      event.context.hostOccurrenceId === (event.name === 'a' ? 'editor/a' : 'reader/b')), 'resolver host context');
    const edited = structuredClone(plan);
    edited.blocks[0].value.title = 'Changed neighbor';
    edited.blocks[0].value.logicalEvidence.title = 'Changed neighbor';
    schemaReads = 0;
    const countedEdit = new Proxy(edited, {get(target, key, receiver) {
      if (key === 'schema') schemaReads++;
      return Reflect.get(target, key, receiver);
    }});
    b.update({occurrenceId: 'reader/b', revision: 2, plan: countedEdit});
    check(schemaReads === oneValidation, 'changed revision validates once before rendering');
    check(b.root !== rootB && b.root.querySelector('h2').textContent === 'Changed neighbor', 'changed occurrence update');
    check(a.root === rootA && details.open && document.querySelector('#a').shadowRoot.activeElement === marker,
      'unrelated update preserves nodes, disclosure and focus');
    check(selection.anchorNode === selectionAnchor && selection.toString() === selectedText,
      'unrelated update preserves selection');
    schemaReads = 0;
    a.update({occurrenceId: 'editor/a', revision: 1, plan: counted});
    check(schemaReads === oneValidation, 'no-op update checks ingress once without caching mutable identity');
    check(a.root === rootA && details.open, 'same revision is a DOM no-op');
    for (const revision of [1, 2]) {
      const malformed = structuredClone(plan);
      malformed.blocks[0].value.displayBody = {kind: 'unsupported'};
      let rejected = false;
      try { a.update({occurrenceId: 'editor/a', revision, plan: malformed}); }
      catch { rejected = true; }
      check(rejected && a.root === rootA && details.open, 'malformed update preserves old DOM even at equal revision');
    }
    let rejectedIdentity = false;
    try { a.update({occurrenceId: 'wrong', revision: 2, plan}); } catch { rejectedIdentity = true; }
    check(rejectedIdentity && a.root === rootA, 'host identity is immutable');
    const currentRootB = b.root;
    b.dispose();
    const eventsBeforeDisposedClick = events.length;
    rootB.querySelector('[data-lean-ref]').dispatchEvent(new MouseEvent('click', {bubbles: true}));
    currentRootB.querySelector('[data-lean-ref]').dispatchEvent(new MouseEvent('click', {bubbles: true}));
    check(events.length === eventsBeforeDisposedClick, 'replaced node listeners detached');
    check(!document.querySelector('#b').shadowRoot.querySelector('.leanprint-document'), 'disposed occurrence removed');
    let rejectedDisposed = false;
    try { b.update({occurrenceId: 'reader/b', revision: 3, plan}); } catch { rejectedDisposed = true; }
    check(rejectedDisposed, 'disposed handle rejects updates');
    b.dispose();
    const compatibility = runtime.mountLeanPrint(document.querySelector('#old'), plan);
    check(compatibility.root.querySelector('.leanprint-declaration'), 'whole-document compatibility mount');
    const superseding = runtime.mountDeclaration(document.querySelector('#old'),
      {occurrenceId: 'new', revision: 'one', plan});
    compatibility.dispose();
    check(superseding.root.isConnected, 'stale disposal cannot clear a newer mount');
    superseding.dispose();
    const fieldsMount = runtime.mountDeclaration(document.querySelector('#old'),
      {occurrenceId: 'structure', revision: 1, plan: structure});
    const field = fieldsMount.root.querySelector('.structure-field');
    const name = field.querySelector('h3');
    const formula = field.querySelector('.field-body');
    const style = getComputedStyle(name);
    check(style.color === 'rgb(21, 101, 169)' && style.fontWeight === '400'
      && style.fontFamily.includes('sans-serif'), 'field names use blue normal sans serif');
    check(!formula.querySelector('.katex-display'), 'planned short field formula uses inline math');
    check(Math.abs(name.getBoundingClientRect().top - formula.getBoundingClientRect().top) < 10
      && formula.getBoundingClientRect().left > name.getBoundingClientRect().right,
      'short formula sits beside field label');
    const described = fieldsMount.root.querySelector('[data-field-id="Example.Struct.positivePartSubsolution"]');
    check(getComputedStyle(described.querySelector('.field-introduction')).color === 'rgb(105, 105, 112)',
      'field explanations use the muted comment color');
    check(getComputedStyle(described.querySelector('.field-name')).color === 'rgb(21, 101, 169)',
      'described field names retain their blue identity color');
    check(getComputedStyle(described.querySelector('.field-body .katex')).color ===
      getComputedStyle(formula.querySelector('.katex')).color,
      'field explanations do not recolor their mathematical condition');
    fieldsMount.dispose();
    const conditionsContainer = document.querySelector('#old');
    for (const conditionPlan of conditions) {
      const original = JSON.stringify(conditionPlan);
      const conditionsMount = runtime.mountDeclaration(conditionsContainer,
        {occurrenceId: 'conditions', revision: 1, plan: conditionPlan});
      for (const width of [800, 320]) {
        conditionsContainer.style.width = `${width}px`;
        const formulas = [...conditionsMount.root.querySelectorAll('.logic-branch > .formula')];
        for (const formula of formulas) {
          const firstToken = formula.querySelector('.katex-html').firstElementChild;
          check(Math.abs(firstToken.getBoundingClientRect().left - formula.getBoundingClientRect().left) < 2,
            `display formulas start at their content edge in a ${width}px host`);
        }
        if (width === 320) {
          const long = formulas[1];
          check(getComputedStyle(long).overflowX === 'auto', 'standalone formulas retain one overflow owner');
          long.scrollLeft = long.scrollWidth;
          const math = long.querySelector('.katex-html');
          const last = math.lastElementChild;
          check(last.getBoundingClientRect().right <= long.getBoundingClientRect().right + 2,
            'the end of a wide formula is reachable after wrapping or scrolling');
        }
      }
      check(JSON.stringify(conditionPlan) === original, 'layout preserves the canonical mathematical packet');
      conditionsMount.dispose();
    }
    conditionsContainer.style.width = '800px';
    const compactEvents = [];
    const compactMount = runtime.mountDeclaration(conditionsContainer,
      {occurrenceId:'compact',revision:1,plan:compact}, {
        onPreview:(target,context)=>compactEvents.push({target,context}),
        onActivate:target=>compactEvents.push({activated:target})});
    const compactRoot = compactMount.root;
    const baseline = () => {const span=document.createElement('span');span.style.cssText='display:inline-block;width:0;height:0;vertical-align:baseline';return span;};
    const labelBaseline=baseline(), formulaBaseline=baseline();
    compactRoot.querySelector('.logic-word').after(labelBaseline);
    compactRoot.querySelector('.formula .katex-html').append(formulaBaseline);
    check(Math.abs(labelBaseline.getBoundingClientRect().top-formulaBaseline.getBoundingClientRect().top)<1,
      'compact quantified sentences share one text/math baseline');
    for(const wrapper of compactRoot.querySelectorAll('.logic-binders,.logic-body,.math-with-fragments'))
      check(getComputedStyle(wrapper).overflowX === 'visible' && getComputedStyle(wrapper).overflowY === 'visible',
        'logical and reference wrappers are not nested scroll viewports');
    const argument = compactRoot.querySelector('[data-lean-ref="92"]');
    argument.dispatchEvent(new PointerEvent('pointerover',{bubbles:true}));
    const preview=compactEvents.at(-1);
    check(preview.target.bindingId==='x' && preview.context.action==='hover', 'preview retains the precise local target');
    check(preview.context.references.length===2 && preview.context.references[1].target.declaration==='Example.square',
      'preview exposes the enclosing definition when hovering its argument');
    check(preview.context.references[0].element===argument, 'preview supplies the actual DOM anchor');
    argument.dispatchEvent(new MouseEvent('click',{bubbles:true}));
    check(compactEvents.at(-1).activated.bindingId==='x', 'activation still selects the exact occurrence');
    compactMount.dispose();
    conditionsContainer.style.removeProperty('width');
    const relationshipBefore = JSON.stringify(relationship);
    const relationEvents = [];
    const relationMount = runtime.mountDeclaration(conditionsContainer,
      {occurrenceId: 'editor/relationship', revision: 1, plan: relationship}, {
        onActivate: (target, context) => relationEvents.push({target, context}),
      });
    const map = relationMount.root.querySelector('.formula');
    check(map && !map.querySelector('.katex-error,.lean-fallback'), 'relationship renders real KaTeX');
    check(!map.textContent.includes('CoeOut') && !map.textContent.includes('data()'),
      'relationship displays a map without class syntax or an invented argument');
    check(relationMount.root.querySelector('details').textContent.includes(
      'instance {n : Nat} : CoeOut (Solution n) (Data n) := ⟨Solution.toData⟩'),
      'relationship retains the complete source disclosure');
    const mapMarker = map.querySelector('[data-lean-ref]');
    mapMarker.dispatchEvent(new MouseEvent('click', {bubbles: true}));
    mapMarker.dispatchEvent(new KeyboardEvent('keydown', {key: 'Enter', bubbles: true}));
    check(relationEvents.length === 2 && relationEvents.every(event =>
      event.target.declaration === 'ProjectionCoercionTest.Solution.toData'
      && event.context.hostOccurrenceId === 'editor/relationship'),
      'projection identity survives mouse and keyboard activation');
    check(JSON.stringify(relationship) === relationshipBefore, 'relationship mounting preserves canonical evidence');
    relationMount.dispose();
    const attachmentEvents = [];
    const objectMount = runtime.mountLeanPrint(conditionsContainer, attachedPlan, {
      onActivate: (target, context) => attachmentEvents.push({target, context}),
    });
    const primary = objectMount.root.querySelector('.attached-declarations');
    const subordinate = primary.querySelector(':scope > .declaration-attachments > .declaration-attachment');
    const objectBlock = attachedPlan.blocks[0];
    const attachmentDeclaration = objectBlock.attachments[0].declaration;
    check(primary && subordinate && primary.contains(subordinate), 'attachment is nested within its main object');
    check(Math.abs(primary.getBoundingClientRect().left - subordinate.getBoundingClientRect().left) < 1,
      'coercions align with the owner instead of using an indented quote');
    check(primary.querySelectorAll('h2').length === 1, 'attached object has one primary declaration heading');
    check(subordinate.querySelector('.attachment-heading h3').textContent === objectBlock.attachments[0].caption
      && !subordinate.querySelector('.declaration-kind,h2'), 'subordinate caption replaces generated instance heading and kind');
    const disclosures = [...primary.querySelectorAll('details.lean-source')];
    check(disclosures.length === 2, 'owner and attachment retain separate source disclosures');
    disclosures.forEach(disclosure => {disclosure.open = true;});
    check(disclosures[0].textContent.includes(objectBlock.owner.source.text)
      && disclosures[1].textContent.includes(attachmentDeclaration.source.text), 'both complete literal sources remain available');
    for (const [node, declaration] of [[primary, objectBlock.owner], [subordinate, attachmentDeclaration]]) {
      check(node.querySelectorAll(':scope > .declaration-context').length === declaration.contextRows.length,
        'each attached declaration retains every context row');
    }
    check(!primary.querySelector('.katex-error') && !subordinate.querySelector('.lean-fallback')
      && subordinate.querySelector('.formula .katex'),
      'subordinate map is rendered by real KaTeX');
    const attachmentMarker = subordinate.querySelector('.formula [data-lean-ref]');
    attachmentMarker.dispatchEvent(new MouseEvent('click', {bubbles: true}));
    attachmentMarker.dispatchEvent(new KeyboardEvent('keydown', {key: 'Enter', bubbles: true}));
    check(attachmentEvents.length === 2 && attachmentEvents.every(event =>
      event.context.declarationId === attachmentDeclaration.id
      && event.context.occurrenceKey === attachmentDeclaration.occurrenceKey),
      'subordinate navigation retains its own semantic declaration and occurrence');
    const preservedRoot = objectMount.root;
    const malformedAttached = structuredClone(attachedPlan);
    malformedAttached.blocks[0].attachments[0].caption = ' ';
    let rejectedAttached = false;
    try {runtime.mountLeanPrint(conditionsContainer, malformedAttached);} catch {rejectedAttached = true;}
    check(rejectedAttached && preservedRoot.isConnected && disclosures.every(disclosure => disclosure.open),
      'malformed attachment packet preserves the mounted object and open sources');
    objectMount.dispose();
    const iframe = document.createElement('iframe');
    document.body.append(iframe);
    const frameDocument = iframe.contentDocument;
    const frameWindow = iframe.contentWindow;
    const frameContainer = frameDocument.createElement('div');
    frameDocument.body.append(frameContainer);
    let iframeActivations = 0;
    const frameMount = runtime.mountDeclaration(frameContainer,
      {occurrenceId: 'iframe/occurrence', revision: 1, plan}, {
        onActivate: (_target, context) => {
          check(context.hostOccurrenceId === 'iframe/occurrence', 'iframe navigation context');
          iframeActivations++;
        },
      });
    check(frameMount.root.ownerDocument === frameDocument, 'mount imports nodes into host document');
    const frameMarker = frameMount.root.querySelector('[data-lean-ref]');
    frameMarker.dispatchEvent(new frameWindow.MouseEvent('click', {bubbles: true}));
    frameMarker.dispatchEvent(new frameWindow.KeyboardEvent('keydown', {key: 'Enter', bubbles: true}));
    check(iframeActivations === 2, 'iframe mouse and keyboard navigation');
    frameMount.update({occurrenceId: 'iframe/occurrence', revision: 2, plan});
    check(frameMount.root.ownerDocument === frameDocument, 'iframe update retains host document');
    frameMount.dispose();
    check(!frameContainer.shadowRoot.querySelector('.leanprint-document'), 'iframe disposal');
    iframe.remove();
    a.dispose();
    return {checks, activationContexts: clicks.map(event => event.context)};
  }, {plan, structure, conditions, relationship, attachedPlan, compact});
  const subscript = fixturePlan([{id:'Example.subscript',displayBody:{kind:'formula',expr:{tex:'\\Omega_{d}',fragments:[
    {kind:'reference',target:{id:'81',declaration:'Example.Space'},children:[{kind:'text',tex:'\\Omega_{'},
      {kind:'reference',target:{id:'82',bindingId:'d'},children:[{kind:'text',tex:'d'}]}, {kind:'text',tex:'}'}]}]}}}]);
  await page.evaluate(plan=>{
    const host=document.createElement('div');host.id='hit-testing';document.body.append(host);
    LeanPrintRuntime.mountLeanPrint(host,plan,{
      onPreview:(_target,context)=>{window.hoverTargets=context.references.map(r=>r.target.declaration);},
      onActivate:target=>{window.clickedBinding=target.bindingId;}});
  },subscript);
  const subscriptMarker=page.locator('#hit-testing [data-lean-ref="82"]');
  await subscriptMarker.hover();
  assert.deepEqual(await page.evaluate(()=>window.hoverTargets),[null,'Example.Space'], 'real pointer reaches the subscript through KaTeX sizing rows');
  await subscriptMarker.click();
  assert.equal(await page.evaluate(()=>window.clickedBinding),'d');
  assert.deepEqual(pageErrors, []);
  process.stdout.write(JSON.stringify({status: 'pass', ...report}) + '\n');
} finally {
  await browser?.close();
  fs.rmSync(scratch, {recursive: true, force: true});
}
