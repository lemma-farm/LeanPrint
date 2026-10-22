/** Test-only shorthand for fully populated canonical plans. Production consumers
 * must decode received packets and must never supply these defaults. */
export function fixtureFormula(input: any = {}): any {
  const f = typeof input === 'string' ? {tex: input} : structuredClone(input);
  const unkey = (v: any): void => {if (v && typeof v === 'object') {delete v.nodeKey; Object.values(v).forEach(unkey);}};
  unkey(f);
  const fragment = (x: any): any => x.kind === 'reference'
    ? {...x, target: {declaration: null, bindingId: null, occurrence: null, ...x.target}, children: x.children.map(fragment)}
    : x.children ? {...x, children: x.children.map(fragment)} : x;
  const part = (x: any) => ({leanFallback: null, fragments: [], ...x, fragments: (x.fragments ?? []).map(fragment)});
  return {tex: '', leanFallback: null, equation: null, provenance: 'unknown', references: [], display: false,
    source: null, evidence: null, ...f, fragments: (f.fragments ?? []).map(fragment),
    equation: f.equation ? {lhs: part(f.equation.lhs), rhs: part(f.equation.rhs)} : null};
}
function binding(input: any): any {
  const f = fixtureFormula(input.formula ?? {tex: input.tex ?? input.id});
  return {id: input.id, tex: f.tex, formula: f, typeTex: input.typeTex ?? 'Type', isProp: input.isProp ?? false,
    role: input.role ?? 'parameter', originalBinding: {id: input.id, name: input.id, display: structuredClone(f),
      type: fixtureFormula(input.typeTex ?? 'Type'), kind: input.isProp ? 'hypothesis' : 'variable', value: null, sources: []}};
}
function logical(input: any): any {
  const n = structuredClone(input);
  if (n.kind === 'formula') return {kind: 'formula', expr: fixtureFormula(n.expr)};
  if (n.kind === 'group') return {kind: 'group', role: n.role, label: n.label ?? '', children: n.children.map(logical)};
  const result: any = {kind: n.kind, label: n.label ?? '', bindings: n.bindings.map(binding), body: logical(n.body)};
  if (n.kind !== 'let') result.continuation = n.continuation ?? '';
  if (n.kind === 'scope') Object.assign(result, {assumptions: n.assumptions ?? false, compactBody: n.compactBody ?? false, joinNextScope: n.joinNextScope ?? false});
  if (n.kind === 'assumption') result.premises = n.premises.map(logical);
  return result;
}
function originalLogical(n: any): any {
  if (n.kind === 'formula') return {formula: {value: structuredClone(n.expr)}};
  if (n.kind === 'group') return {group: {role: n.role, label: n.label, children: n.children.map(originalLogical)}};
  const result: any = {bindings: n.bindings.map((b: any) => b.originalBinding), body: originalLogical(n.body)};
  if (n.kind !== 'let') result.header = {kind: n.kind === 'assumption' ? 'assumption' : 'universal', label: n.label,
    continuation: n.continuation, inferContinuation: false};
  if (n.kind === 'assumption') result.premises = n.premises.map(originalLogical);
  return {[n.kind === 'let' ? 'letBindings' : n.kind]: result};
}
function field(input: any): any {
  const body = logical(input.body ?? {kind: 'formula', expr: {tex: 'X'}});
  const evidence = {id: input.id ?? input.name, name: input.name, binderId: input.binderId ?? null, doc: input.doc ?? '',
    isProp: input.isProp ?? false, binding: fixtureFormula(input.name), type: originalLogical(body), parent: false, sources: input.sources ?? []};
  return {...evidence, body, inlineCandidate: input.inlineCandidate ?? true, evidence,
    // Only the planned-field wire keys are retained below.
  };
}
function plannedField(input: any): any {
  const f = field(input);
  const {binding: _binding, type: _type, parent: _parent, ...result} = f;
  return result;
}
function identify(v: any, path: string, fragmentKeys: boolean): void {
  if (Array.isArray(v)) {v.forEach((x, i) => identify(x, `${path}/${i}`, fragmentKeys)); return;}
  if (!v || typeof v !== 'object') return;
  if ('kind' in v || 'tex' in v) v.nodeKey = path;
  for (const key of Object.keys(v)) if (!['nodeKey','evidence','logicalEvidence','originalBinding','provenance','source'].includes(key)
    && !(key === 'fragments' && !fragmentKeys)) identify(v[key], `${path}/${key}`, fragmentKeys);
}
function declaration(input: any, path: string, version: number): any {
  const displayBody = logical(input.displayBody ?? {kind: 'formula', expr: {tex: 'True'}});
  const contextRows = (input.contextRows ?? []).map((r: any) => ({label: r.label, bindings: r.bindings.map(binding)}));
  const context = contextRows.flatMap((r: any) => r.bindings);
  const fields = (input.fields ?? []).map(plannedField);
  const parents = (input.parents ?? []).map((p: any) => ({name: p.name, type: fixtureFormula(p.type),
    components: p.components ? fixtureFormula(p.components) : null, fields: p.fields.map(plannedField)}));
  const original: any = {id: input.id, selectionKey: input.selectionKey ?? path, nodeKey: '', title: input.title ?? input.id,
    kind: input.kind ?? 'theorem', sourceKind: '', section: '', doc: input.doc ?? '', leanType: input.leanType ?? '',
    hasSorry: input.hasSorry ?? false, newPage: input.newPage ?? false, htmlMacros: input.htmlMacros ?? {},
    context: context.map((b: any) => b.originalBinding), body: originalLogical(displayBody), signature: input.signature ? fixtureFormula(input.signature) : null,
    definition: null, parents: parents.map((p: any) => ({...p, fields: p.fields.map((f: any) => f.evidence)})),
    fields: fields.map((f: any) => f.evidence), fieldPresentation: [], source: input.source ?? null, owner: null,
    sourceAbsence: {unknown: {reason: 'Synthetic fixture has no authored source'}}, writtenAs: input.writtenAs ? fixtureFormula(input.writtenAs) : null, evidence: null};
  const d = {id: original.id, name: original.id, nodeKey: '', occurrenceKey: input.occurrenceKey ?? `${path}/${input.id}`,
    selectionKey: original.selectionKey, title: original.title, kind: original.kind, sourceKind: '', section: '', doc: original.doc,
    leanType: original.leanType, hasSorry: original.hasSorry, newPage: original.newPage, htmlMacros: original.htmlMacros,
    context, contextRows, body: displayBody, displayBody: structuredClone(displayBody), equation: null, definitionLabel: '', fieldsLabel: input.fieldsLabel ?? (fields.length ? 'Contains the fields' : ''),
    signature: original.signature, lhs: null, isProp: false, presentation: null, fields, parents, source: original.source, writtenAs: original.writtenAs,
    sourceMetadata: {version: 1, owner: null, availability: original.source ? 'available' : 'unknown', reason: original.source ? null : original.sourceAbsence.unknown.reason}, logicalEvidence: original};
  const canonical = JSON.parse(JSON.stringify(d));
  identify(canonical, canonical.occurrenceKey, version === 1);
  for (const key of Object.keys(input)) delete input[key];
  return Object.assign(input, canonical);
}
function hasFallback(v: any): boolean {
  if (!v || typeof v !== 'object') return false;
  if (v.kind === 'fallback' || (typeof v.leanFallback === 'string')) return true;
  return Object.values(v).some(hasFallback);
}
/** Mutates only caller-owned test objects, retaining declaration references. */
export function completeFixturePlan(input: any): any {
  const declarations: any[] = [];
  const visit = (blocks: any[], path: string): void => blocks.forEach((b, i) => {
    const p = `${path}/${i}`;
    if (b.kind === 'declaration') {declaration(b.value, p, input.contractVersion); declarations.push(b.value);}
    else if (b.kind === 'section' || b.kind === 'editorialGroup' || b.kind === 'inclusion') {b.id ??= p; visit(b.children, p);}
    else if (b.kind === 'formula') b.expr = fixtureFormula(b.expr);
  });
  visit(input.blocks, 'document');
  if (input.contractVersion === 1 && Array.isArray(input.declarations)) input.declarations.forEach((d: any, i: number) => {
    if (!declarations.includes(d)) {
      d.occurrenceKey ??= declarations[i]?.occurrenceKey;
      d.selectionKey ??= declarations[i]?.selectionKey;
      declaration(d, `document/${i}`, input.contractVersion);
    }
  });
  input.assets = {texPreamble: '', glyphs: {}, ...input.assets};
  const selected = declarations.map(d => ({key: d.selectionKey, declarationId: d.id, disposition: 'render', reason: null}));
  const rendered: any[] = [], fallback: any[] = [];
  declarations.forEach(d => (hasFallback(d.displayBody) || hasFallback(d.fields) || hasFallback(d.parents) || hasFallback(d.writtenAs) ? fallback : rendered).push({
    selectionKey: d.selectionKey, declarationId: d.id, occurrenceKey: d.occurrenceKey}));
  input.coverage = {version: 1, selectionKnown: true, selected, rendered, fallback, unavailable: [], omitted: [], accountingComplete: true,
    counts: {selected: selected.length, rendered: rendered.length, fallback: fallback.length, unavailable: 0, omitted: 0}};
  input.diagnostics = {version: 1, entries: fallback.map(f => ({severity: 'warning', code: 'presentation.fallback', message: 'Fixture contains fallback',
    selectionKey: f.selectionKey, occurrenceKey: f.occurrenceKey}))};
  return input;
}
export function fixturePlan(declarations: any[], options: any = {}): any {
  return completeFixturePlan({schema: 3, contractVersion: 2, title: 'Test document', assets: {htmlMacros: {}},
    blocks: declarations.map(value => ({kind: 'declaration', value})), ...options});
}
