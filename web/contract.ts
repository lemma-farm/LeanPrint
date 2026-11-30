/** Runtime boundary for the canonical Lean schema-3 plan. This checks structural
 * and supplied-reference invariants, never interprets Lean expressions or TeX.
 * The Lean producer remains the authority for mathematical presentation choices.
 */
export class PlanContractError extends Error {
  constructor(message: string) { super(message); this.name = 'PlanContractError'; }
}
export interface SourceSpan {file: string; startByte: number; endByte: number; text: string}
export interface NavigationTarget {id: string; declaration: string | null; bindingId: string | null; occurrence: number | null}
export type MathFragment =
  | {kind: 'text'; tex: string}
  | {kind: 'fallback'; tex: string; generatedLean: string}
  | {kind: 'reference'; target: NavigationTarget; children: MathFragment[]}
  | {kind: 'group'; children: MathFragment[]};
export interface FormulaPart {tex: string; leanFallback: string | null; fragments: MathFragment[]}
export interface Formula extends FormulaPart {
  equation: {lhs: FormulaPart; rhs: FormulaPart} | null;
  provenance: unknown; references: string[]; display: boolean;
  source: SourceSpan | null; evidence?: unknown; nodeKey?: string;
}
export interface PlannedBinding {id: string; tex: string; formula: Formula; typeTex: string; isProp: boolean; role: string; originalBinding?: unknown; bindingIds?: string[]}
export type PlannedLogical =
  | {kind: 'formula'; expr: Formula}
  | {kind: 'scope'; label: string; assumptions: boolean; bindings: PlannedBinding[]; continuation: string; body: PlannedLogical; compactBody: boolean; joinNextScope: boolean}
  | {kind: 'assumption'; label: string; bindings: PlannedBinding[]; premises: PlannedLogical[]; continuation: string; body: PlannedLogical}
  | {kind: 'let'; label: string; bindings: PlannedBinding[]; body: PlannedLogical}
  | {kind: 'group'; role: 'sequence' | 'alternatives' | 'equivalence'; label: string; children: PlannedLogical[]};
export interface FieldPresentation {caption: string; description: string}
export interface DeclarationIntroduction {signature: Formula | null; lead: Formula | null; label: string}
export interface ProjectionRelationship {
  family: 'Coe' | 'CoeOut'; owner: string; parent: string; projection: string;
  sourceType: Formula; targetType: Formula; map: Formula;
}
export interface PlannedField {
  id: string; name: string; doc: string; body: PlannedLogical; inlineCandidate: boolean;
  presentation?: FieldPresentation; [key: string]: unknown;
}
export interface PlannedDeclaration {
  id: string; occurrenceKey: string; selectionKey: string; nodeKey: string;
  kind: 'theorem' | 'definition' | 'structure' | 'inductive' | 'literal'; title: string;
  context: PlannedBinding[]; contextRows: {label: string; bindings: PlannedBinding[]}[];
  body?: PlannedLogical; displayBody: PlannedLogical;
  introduction?: DeclarationIntroduction;
  [key: string]: unknown;
}
export type PlannedBlock =
  | {kind: 'declaration'; value: PlannedDeclaration}
  | {kind: 'attachedDeclarations'; owner: PlannedDeclaration; attachments: {caption: string; declaration: PlannedDeclaration}[]}
  | {kind: 'paragraph'; text: string}
  | {kind: 'formula'; expr: Formula}
  | {kind: 'literal'; source: SourceSpan}
  | {kind: 'section'; id: string; title: string; level: number; children: PlannedBlock[]}
  | {kind: 'editorialGroup'; id: string; title: string; note: string; children: PlannedBlock[]}
  | {kind: 'inclusion'; id: string; children: PlannedBlock[]};
export interface RenderPlan {
  schema: 3; contractVersion: 1 | 2 | 3 | 4 | 5 | 6; title: string; blocks: PlannedBlock[];
  assets: {texPreamble: string; htmlMacros: unknown; glyphs: unknown};
  coverage: unknown; diagnostics: unknown; declarations?: PlannedDeclaration[];
}

/** Compatibility is a projection, never a mutation of source metadata. */
export function resolvedFieldPresentation(field: PlannedField): FieldPresentation {
  return field.presentation ?? {caption: field.name, description: field.doc};
}
export function resolvedDeclarationIntroduction(declaration: PlannedDeclaration): DeclarationIntroduction {
  return declaration.introduction ?? {
    signature: declaration.signature as Formula | null,
    lead: declaration.kind === 'definition' && declaration.definitionLabel ? declaration.lhs as Formula | null : null,
    label: declaration.kind === 'definition' ? declaration.definitionLabel as string : '',
  };
}

/** Association metadata from a validated plan; hosts choose where to mount an
 * independently compiled relationship using declaration/occurrence identities. */
export function projectionRelationshipOf(declaration: PlannedDeclaration): ProjectionRelationship | null {
  return (declaration.logicalEvidence as {relationship?: ProjectionRelationship | null} | undefined)?.relationship
    ?? declaration.projectionRelationship as ProjectionRelationship | null ?? null;
}

type Value = any;
type Check = (value: Value, path: string) => void;
const fail = (path: string, message: string): never => {throw new PlanContractError(`${path}: ${message}`);};
const require = (condition: unknown, path: string, message: string): void => {if (!condition) fail(path, message);};
const object = (v: Value, p: string) => require(v !== null && typeof v === 'object' && !Array.isArray(v), p, 'expected object');
const string: Check = (v, p) => require(typeof v === 'string', p, 'expected string');
const bool: Check = (v, p) => require(typeof v === 'boolean', p, 'expected boolean');
const nat: Check = (v, p) => require(Number.isSafeInteger(v) && v >= 0, p, 'expected nonnegative safe integer');
const json: Check = (v, p) => require(v !== undefined, p, 'required JSON field missing');
const nullable = (check: Check): Check => (v, p) => {if (v !== null) check(v, p);};
const array = (check: Check): Check => (v, p) => {
  require(Array.isArray(v), p, 'expected array');
  v.forEach((x: Value, i: number) => check(x, `${p}/${i}`));
};
const choice = (...values: Value[]): Check => (v, p) => require(values.includes(v), p, `expected ${values.join(' | ')}`);
const struct = (fields: Record<string, Check>, node = false): Check => (v, p) => {
  object(v, p);
  for (const [key, check] of Object.entries(fields)) check(v[key], `${p}/${key}`);
  for (const key of Object.keys(v)) require(Object.hasOwn(fields, key) || (node && key === 'nodeKey'), `${p}/${key}`, 'unknown contract field');
  if (Object.hasOwn(v, 'nodeKey')) string(v.nodeKey, `${p}/nodeKey`);
};
const withOptional = (fields: Record<string, Check>, optional: Record<string, Check>): Check => (v, p) => {
  object(v, p);
  struct({...fields, ...Object.fromEntries(Object.entries(optional).filter(([key]) => Object.hasOwn(v, key)))})(v, p);
};
const lazy = (get: () => Check): Check => (v, p) => get()(v, p);
const tagged = (tag: string, variants: Record<string, Check>): Check => (v, p) => {
  object(v, p); string(v[tag], `${p}/${tag}`);
  require(Object.hasOwn(variants, v[tag]), `${p}/${tag}`, `unknown ${tag}: ${v[tag]}`);
  variants[v[tag]](v, p);
};
const sum = (variants: Record<string, Check>, constants: string[] = []): Check => (v, p) => {
  if (typeof v === 'string' && constants.includes(v)) return;
  object(v, p); const keys = Object.keys(v);
  require(keys.length === 1 && Object.hasOwn(variants, keys[0]), p, 'unknown or malformed Lean constructor');
  variants[keys[0]](v[keys[0]], `${p}/${keys[0]}`);
};
export function sameJson(left: Value, right: Value, ignoreNodeKeys = false): boolean {
  if (left === right) return true;
  if (left === null || right === null || typeof left !== 'object' || typeof right !== 'object') return false;
  if (Array.isArray(left) || Array.isArray(right)) return Array.isArray(left) && Array.isArray(right)
    && left.length === right.length && left.every((v, i) => sameJson(v, right[i], ignoreNodeKeys));
  const keys = Object.keys(left).filter(k => !ignoreNodeKeys || k !== 'nodeKey');
  return keys.length === Object.keys(right).filter(k => !ignoreNodeKeys || k !== 'nodeKey').length
    && keys.every(k => Object.hasOwn(right, k) && sameJson(left[k], right[k], ignoreNodeKeys && !['evidence', 'logicalEvidence', 'originalBinding', 'provenance', 'source'].includes(k)));
}
const source = struct({file: string, startByte: nat, endByte: nat, text: string});
const origin = sum({literal: struct({span: source}), elaborated: struct({declaration: string, pretty: string}),
  derived: struct({rule: string, sources: array(string)}), legacy: struct({description: string})}, ['unknown']);
const target = struct({id: string, declaration: nullable(string), bindingId: nullable(string), occurrence: nullable(nat)});
const fragment: Check = tagged('kind', {
  text: struct({kind: choice('text'), tex: string}, true),
  fallback: struct({kind: choice('fallback'), tex: string, generatedLean: string}, true),
  reference: struct({kind: choice('reference'), target, children: array(lazy(() => fragment))}, true),
  group: struct({kind: choice('group'), children: array(lazy(() => fragment))}, true),
});
const part = struct({tex: string, leanFallback: nullable(string), fragments: array(fragment)}, true);
const equation = struct({lhs: part, rhs: part});
const formula = struct({tex: string, leanFallback: nullable(string), fragments: array(fragment), equation: nullable(equation),
  provenance: origin, references: array(string), display: bool, source: nullable(source), evidence: json}, true);
const bindingKind = choice('variable', 'hypothesis', 'instance');
const binding = struct({id: string, name: string, display: formula, type: formula, kind: bindingKind,
  value: nullable(formula), sources: array(json)});
const scopeHeader = struct({kind: choice('universal', 'existential', 'assumption', 'custom'), label: string,
  continuation: string, inferContinuation: bool});
const v6ScopeHeader = struct({kind: choice('universal', 'existential', 'comprehension', 'assumption', 'custom'), label: string,
  continuation: string, inferContinuation: bool});
const groupRole = choice('sequence', 'alternatives', 'equivalence');
function logicalChecker(header: Check): Check {
  const logical: Check = sum({
  formula: struct({value: formula}),
  scope: struct({header, bindings: array(binding), body: lazy(() => logical)}),
  assumption: struct({header, bindings: array(binding), premises: array(lazy(() => logical)), body: lazy(() => logical)}),
  letBindings: struct({bindings: array(binding), body: lazy(() => logical)}),
  group: struct({role: groupRole, label: string, children: array(lazy(() => logical))}),
  });
  return logical;
}
const logical = logicalChecker(scopeHeader);
const v6Logical = logicalChecker(v6ScopeHeader);
const field = struct({id: string, binderId: nullable(string), name: string, doc: string, isProp: bool,
  binding: formula, type: logical, parent: bool, sources: array(string)});
const parent = struct({name: string, type: formula, components: nullable(formula), fields: array(field)});
const definition = struct({lhs: formula, body: logical, presentation: nullable(logical), isProp: bool, resultType: nullable(formula)});
const owner = struct({moduleName: string, declaration: nullable(string), file: nullable(string)});
const absence = sum({unknown: struct({reason: string}), unavailable: struct({reason: string})});
const declarationKind = choice('theorem', 'definition', 'structure', 'inductive', 'literal');
const originalFields = {id: string, selectionKey: string, nodeKey: string, title: string, kind: declarationKind,
  sourceKind: string, section: string, doc: string, leanType: string, hasSorry: bool, newPage: bool, htmlMacros: json,
  context: array(binding), body: logical, signature: nullable(formula), definition: nullable(definition),
  parents: array(parent), fields: array(field), fieldPresentation: array(field), source: nullable(source),
  owner: nullable(owner), sourceAbsence: absence, writtenAs: nullable(formula), evidence: json};
const original = withOptional(originalFields, {inductiveRecursive: bool});
const relationship = struct({family: choice('Coe', 'CoeOut'), owner: string, parent: string, projection: string,
  sourceType: formula, targetType: formula, map: formula});
const v4Original = withOptional({...originalFields, relationship: nullable(relationship)}, {inductiveRecursive: bool});
const v6Field = struct({id: string, binderId: nullable(string), name: string, doc: string, isProp: bool,
  binding: formula, type: v6Logical, parent: bool, sources: array(string)});
const v6Parent = withOptional({name: string, type: formula, components: nullable(formula), fields: array(v6Field)}, {receiver: formula});
const v6Definition = struct({lhs: formula, body: v6Logical, presentation: nullable(v6Logical), isProp: bool, resultType: nullable(formula)});
const v6Original = withOptional({...originalFields, body: v6Logical, definition: nullable(v6Definition),
  fields: array(v6Field), fieldPresentation: array(v6Field), parents: array(v6Parent), relationship: nullable(relationship)}, {inductiveRecursive: bool});
const plannedBinding = struct({id: string, tex: string, formula, typeTex: string, isProp: bool, role: string, originalBinding: binding}, true);
const plannedLogical: Check = tagged('kind', {
  formula: struct({kind: choice('formula'), expr: formula}, true),
  scope: struct({kind: choice('scope'), label: string, assumptions: bool, bindings: array(plannedBinding), continuation: string,
    body: lazy(() => plannedLogical), compactBody: bool, joinNextScope: bool}, true),
  assumption: struct({kind: choice('assumption'), label: string, bindings: array(plannedBinding), premises: array(lazy(() => plannedLogical)),
    continuation: string, body: lazy(() => plannedLogical)}, true),
  let: struct({kind: choice('let'), label: string, bindings: array(plannedBinding), body: lazy(() => plannedLogical)}, true),
  group: struct({kind: choice('group'), role: groupRole, label: string, children: array(lazy(() => plannedLogical))}, true),
});
const plannedFieldFields = {id: string, name: string, binderId: nullable(string), doc: string, isProp: bool,
  body: plannedLogical, inlineCandidate: bool, sources: array(string), evidence: field};
const plannedField = struct(plannedFieldFields);
const plannedParent = struct({name: string, type: formula, components: nullable(formula), fields: array(plannedField)});
const sourceMetadata = struct({version: choice(1), owner: nullable(owner), availability: choice('available', 'unknown', 'unavailable'), reason: nullable(string)});
const declarationFields = {id: string, name: string, nodeKey: string, occurrenceKey: string, selectionKey: string, title: string,
  kind: declarationKind, sourceKind: string, section: string, doc: string, leanType: string, hasSorry: bool, newPage: bool,
  htmlMacros: json, context: array(plannedBinding), body: plannedLogical,
  contextRows: array(struct({label: string, bindings: array(plannedBinding)})), displayBody: plannedLogical,
  equation: nullable(formula), definitionLabel: string, fieldsLabel: string, signature: nullable(formula), lhs: nullable(formula), isProp: bool,
  presentation: nullable(plannedLogical), fields: array(plannedField), parents: array(plannedParent), source: nullable(source),
  writtenAs: nullable(formula), sourceMetadata, logicalEvidence: original};
const declaration = struct(declarationFields);
const fieldPresentation = struct({caption: string, description: string});
const introduction = struct({signature: nullable(formula), lead: nullable(formula), label: string});
const v3Field = struct({...plannedFieldFields, presentation: fieldPresentation});
const v3DeclarationFields = {...declarationFields, introduction,
  fields: array(v3Field), parents: array(struct({name: string, type: formula,
    components: nullable(formula), fields: array(v3Field)}))};
const v3Declaration = struct(v3DeclarationFields);
const v4Declaration = struct({...v3DeclarationFields, logicalEvidence: v4Original});
const v6PlannedField = struct({...plannedFieldFields, evidence: v6Field, presentation: fieldPresentation});
const v6Declaration = struct({...v3DeclarationFields, logicalEvidence: v6Original, fields: array(v6PlannedField),
  parents: array(withOptional({name: string, type: formula, components: nullable(formula), fields: array(v6PlannedField)}, {receiver: formula}))});
function blockChecker(declarationCheck: Check, attachments = false, formulaCheck: Check = formula): Check {
  const block: Check = tagged('kind', {
    ...(attachments ? {attachedDeclarations: struct({kind: choice('attachedDeclarations'), owner: declarationCheck,
      attachments: array(struct({caption: string, declaration: declarationCheck}))})} : {}),
    declaration: struct({kind: choice('declaration'), value: declarationCheck}), paragraph: struct({kind: choice('paragraph'), text: string}),
    formula: struct({kind: choice('formula'), expr: formulaCheck}), literal: struct({kind: choice('literal'), source}),
    section: struct({kind: choice('section'), id: string, title: string, level: nat, children: array(lazy(() => block))}),
    editorialGroup: struct({kind: choice('editorialGroup'), id: string, title: string, note: string, children: array(lazy(() => block))}),
    inclusion: struct({kind: choice('inclusion'), id: string, children: array(lazy(() => block))}),
  });
  return block;
}
const block = blockChecker(declaration);
const v3Block = blockChecker(v3Declaration);
const v4Block = blockChecker(v4Declaration);
const v5Block = blockChecker(v4Declaration, true);
const v6Block = blockChecker(v6Declaration, true);
const selection = struct({key: string, declarationId: nullable(string), disposition: choice('render', 'unavailable', 'omitted'), reason: nullable(string)});
const coverageEntry = struct({selectionKey: string, declarationId: string, occurrenceKey: string});
const coverage = struct({version: choice(1), selectionKnown: bool, selected: array(selection), rendered: array(coverageEntry),
  fallback: array(coverageEntry), unavailable: array(selection), omitted: array(selection), accountingComplete: bool,
  counts: struct({selected: nullable(nat), rendered: nat, fallback: nat, unavailable: nat, omitted: nat})});
const diagnostic = struct({severity: choice('information', 'warning', 'error'), code: string, message: string,
  selectionKey: nullable(string), occurrenceKey: nullable(string)});
const topFields = {schema: choice(3), contractVersion: choice(1, 2, 3, 4, 5, 6), title: string,
  assets: struct({texPreamble: string, htmlMacros: json, glyphs: json}), blocks: array(block), coverage,
  diagnostics: struct({version: choice(1), entries: array(diagnostic)})};

function checkSource(s: Value, p: string): void {
  require(s.endByte >= s.startByte && s.endByte - s.startByte === new TextEncoder().encode(s.text).length, p, 'source range does not match literal UTF-8 bytes');
}
function checkFragments(tex: string, fragments: Value[], p: string): void {
  const plain = (f: Value): string => {
    if (f.kind === 'fallback') require(f.tex.length && f.generatedLean.length, p, 'empty generated fallback fragment');
    if (f.kind === 'reference') {
      require(/^[0-9_]+$/.test(f.target.id), p, 'invalid encoded navigation identity');
      require(f.target.bindingId === null || f.target.bindingId.length, p, 'empty navigation binder identity');
    }
    return f.kind === 'text' || f.kind === 'fallback' ? f.tex : f.children.map(plain).join('');
  };
  if (fragments.length) require(fragments.map(plain).join('') === tex, p, 'mathematical fragments change visible TeX');
}
function checkFormula(f: Value, scope: Set<string>, p: string, selected = false): void {
  for (const ref of f.references) require(scope.has(ref), p, `free presentation reference: ${ref}`);
  if (f.source) checkSource(f.source, `${p}/source`);
  if (f.provenance?.literal) checkSource(f.provenance.literal.span, `${p}/provenance/literal`);
  checkFragments(f.tex, f.fragments, p);
  const visible = (part: Value) => require((part.leanFallback ?? part.tex).trim().length, p, 'unresolved mathematical presentation: selected formula is blank');
  if (f.equation) {
    require(f.leanFallback === null && f.tex === `${f.equation.lhs.tex} := ${f.equation.rhs.tex}`, p, 'equation parts contradict mathematical display');
    for (const part of [f.equation.lhs, f.equation.rhs]) {checkFragments(part.tex, part.fragments, p); if (selected) visible(part);}
  } else if (selected) visible(f);
}
function checkBindings(bindings: Value[], initial: Set<string>, p: string, planned = false, selected = false): Set<string> {
  const scope = new Set(initial);
  for (const [i, item] of bindings.entries()) {
    const b = planned ? item.originalBinding : item, path = `${p}/${i}`;
    checkFormula(b.type, scope, `${path}/type`);
    if (b.value) checkFormula(b.value, scope, `${path}/value`);
    const ids = new Set([b.id, ...b.sources.map((s: Value) => s?.id).filter((id: Value) => typeof id === 'string')].filter(Boolean));
    for (const id of ids) {require(!scope.has(id as string), path, `duplicate presentation binder: ${id}`); scope.add(id as string);}
    checkFormula(b.display, scope, `${path}/display`);
    if (planned) {
      require(item.id === b.id && item.tex === item.formula.tex && item.typeTex === b.type.tex && item.isProp === (b.kind !== 'variable'), path, 'planned binding contradicts retained evidence');
      checkFormula(item.formula, scope, `${path}/formula`, selected);
    }
  }
  return scope;
}
function checkLogical(node: Value, scope: Set<string>, p: string, planned = false, selected = false): void {
  const kind = planned ? node.kind : Object.keys(node)[0], n = planned ? node : node[kind];
  if (kind === 'formula') {checkFormula(planned ? n.expr : n.value, scope, p, selected); return;}
  if (kind === 'group') {n.children.forEach((c: Value, i: number) => checkLogical(c, scope, `${p}/${i}`, planned, selected)); return;}
  let next = scope;
  if (kind === 'assumption') {
    if (!planned) require(n.header.kind === 'assumption', p, 'structured premises require assumption scope');
    require(n.bindings.length === n.premises.length, p, 'assumption premise/binding count mismatch');
    n.bindings.forEach((b: Value, i: number) => {
      checkLogical(n.premises[i], next, `${p}/premises/${i}`, planned, selected);
      next = checkBindings([b], next, `${p}/bindings/${i}`, planned);
    });
  } else next = checkBindings(n.bindings, next, `${p}/bindings`, planned, selected);
  checkLogical(n.body, next, `${p}/body`, planned, selected);
}
function checkFields(fields: Value[], initial: Set<string>, p: string): Set<string> {
  let scope = new Set(initial);
  for (const [i, f] of fields.entries()) {
    const path = `${p}/${i}`; checkLogical(f.type, scope, `${path}/type`);
    if (f.binderId !== null) {require(f.binderId.length && !scope.has(f.binderId), path, 'invalid record-field binder'); scope.add(f.binderId);}
    checkFormula(f.binding, scope, `${path}/binding`);
  }
  return scope;
}
function checkOriginal(d: Value, p: string): void {
  require(d.id.length, p, 'empty declaration identity');
  if (d.owner) require(d.owner.moduleName.length, p, 'empty source owner module');
  if (!d.source) require(Object.values(d.sourceAbsence).some((x: Value) => x.reason.length), p, 'missing source requires explanation');
  const scope = checkBindings(d.context, new Set(), `${p}/context`);
  checkLogical(d.body, scope, `${p}/body`);
  if (d.definition) {
    const def = d.definition; checkFormula(def.lhs, scope, `${p}/definition/lhs`); checkLogical(def.body, scope, `${p}/definition/body`);
    if (def.presentation) checkLogical(def.presentation, scope, `${p}/definition/presentation`);
    if (def.resultType) checkFormula(def.resultType, scope, `${p}/definition/resultType`);
  }
  for (const key of ['signature', 'writtenAs']) if (d[key]) checkFormula(d[key], scope, `${p}/${key}`);
  if (d.relationship) {
    const r = d.relationship;
    require(d.kind === 'definition' && d.definition !== null && d.sourceKind === 'instance',
      p, 'Projection relationships require the original instance definition');
    require(r.owner.length && r.parent.length && r.projection.length, `${p}/relationship`, 'Invalid projection relationship identity');
    for (const key of ['sourceType', 'targetType', 'map']) {
      const part = r[key], path = `${p}/relationship/${key}`;
      checkFormula(part, scope, path, true);
      require(part.tex.trim().length && part.equation === null, path,
        'Projection relationship components require composable mathematical TeX');
    }
  }
  if (d.source) checkSource(d.source, `${p}/source`);
  let fields = checkFields(d.fields, scope, `${p}/fields`);
  for (const parent of d.parents) {
    if (parent.receiver) checkFormula(parent.receiver, fields, `${p}/parents/receiver`);
    checkFormula(parent.type, fields, `${p}/parents/type`); fields = checkFields(parent.fields, fields, `${p}/parents/fields`);
    if (parent.components) checkFormula(parent.components, fields, `${p}/parents/components`);
  }
  for (const f of d.fieldPresentation) {checkFormula(f.binding, fields, `${p}/fieldPresentation`); checkLogical(f.type, fields, `${p}/fieldPresentation`);}
}
/** Retained typed evidence has no display decorations. Opaque JSON evidence,
 * macro dictionaries and binding-source payloads are intentionally not decoded. */
function checkUndecorated(v: Value, path: string, declarationRoot = false): void {
  if (Array.isArray(v)) {v.forEach((x, i) => checkUndecorated(x, `${path}/${i}`)); return;}
  if (!v || typeof v !== 'object') return;
  if (!declarationRoot) require(!Object.hasOwn(v, 'nodeKey'), path, 'unexpected nodeKey outside decorated display');
  for (const [key, value] of Object.entries(v)) {
    if (['nodeKey', 'evidence', 'htmlMacros', 'sources'].includes(key)) continue;
    checkUndecorated(value, `${path}/${key}`);
  }
}
/** Node keys are serialization paths, not persistent host occurrence identities. */
function checkNodeKeys(v: Value, path: string, fragments: boolean): void {
  if (Array.isArray(v)) {v.forEach((x, i) => checkNodeKeys(x, `${path}/${i}`, fragments)); return;}
  if (!v || typeof v !== 'object') return;
  if (Object.hasOwn(v, 'kind') || Object.hasOwn(v, 'tex')) require(v.nodeKey === path, path, 'missing or noncanonical nodeKey');
  for (const [key, value] of Object.entries(v)) {
    if (key === 'originalBinding' || key === 'logicalEvidence') {checkUndecorated(value, `${path}/${key}`, key === 'logicalEvidence'); continue;}
    if (key === 'fragments' && !fragments) {checkUndecorated(value, `${path}/${key}`); continue;}
    if (['nodeKey', 'evidence', 'provenance', 'source'].includes(key)) continue;
    checkNodeKeys(value, `${path}/${key}`, fragments);
  }
}
function checkDeclaration(d: Value, p: string, version: number): void {
  const original = d.logicalEvidence; checkOriginal(original, `${p}/logicalEvidence`);
  checkNodeKeys(d, d.occurrenceKey, version === 1);
  for (const key of ['id','selectionKey','title','kind','sourceKind','section','doc','leanType','hasSorry','newPage','htmlMacros','signature','source','writtenAs'])
    require(sameJson(d[key], original[key], true), `${p}/${key}`, 'display metadata contradicts declaration evidence');
  require(d.name === original.id && sameJson(d.lhs, original.definition?.lhs ?? null, true) && d.isProp === (original.definition?.isProp ?? false), p, 'definition metadata contradicts evidence');
  const availability = original.source ? 'available' : Object.keys(original.sourceAbsence)[0];
  const reason = original.source ? null : original.sourceAbsence[availability].reason;
  require(sameJson(d.sourceMetadata, {version: 1, owner: original.owner, availability, reason}), `${p}/sourceMetadata`, 'source metadata contradicts evidence');
  const scope = checkBindings(d.context, new Set(), `${p}/context`, true, d.kind !== 'literal');
  require(sameJson(d.contextRows.flatMap((r: Value) => r.bindings), d.context, true), `${p}/contextRows`, 'context rows omit, duplicate or reorder bindings');
  if (version < 3 && d.signature) checkFormula(d.signature, scope, `${p}/signature`, true);
  if (version >= 3) for (const key of ['signature', 'lead']) {
    if (d.introduction[key]) checkFormula(d.introduction[key], scope, `${p}/introduction/${key}`, true);
  }
  if (d.kind === 'theorem' || d.kind === 'definition') {
    checkLogical(d.displayBody, scope, `${p}/displayBody`, true, true);
    if (version < 3 && d.definitionLabel && d.lhs) checkFormula(d.lhs, scope, `${p}/lhs`, true);
  }
  if (d.kind === 'literal' && d.writtenAs) checkFormula(d.writtenAs, scope, `${p}/writtenAs`, true);
  let fields = checkFields(original.fields, scope, `${p}/logicalEvidence/fields`);
  const checkFieldMetadata = (f: Value) => {
    for (const key of ['id','name','binderId','doc','isProp','sources']) require(sameJson(f[key], f.evidence[key]), `${p}/fields/${f.id}/${key}`, 'field contradicts evidence');
  };
  require(d.parents.length === original.parents.length, `${p}/parents`, 'parent inventory contradicts source evidence');
  for (const [i, parent] of d.parents.entries()) {
    const evidence = original.parents[i];
    for (const key of ['name', 'type', 'components', ...(version >= 6 ? ['receiver'] : [])])
      require(sameJson(parent[key], evidence[key], true), `${p}/parents/${i}/${key}`, 'parent contradicts source evidence');
    require(parent.fields.length === 0 || sameJson(parent.fields.map((f: Value) => f.evidence), evidence.fields),
      `${p}/parents/${i}/fields`, 'inherited fields must be omitted or expanded completely in source order');
    checkFormula(parent.type, fields, `${p}/parents/type`, d.kind === 'structure');
    if (parent.receiver) checkFormula(parent.receiver, fields, `${p}/parents/receiver`, d.kind === 'structure');
    for (const [j, sourceField] of evidence.fields.entries()) {
      fields = checkFields([sourceField], fields, `${p}/logicalEvidence/parents/${i}/fields/${j}`);
      if (parent.fields.length) {
        const f = parent.fields[j];
        checkFieldMetadata(f);
        checkLogical(f.body, fields, `${p}/parents/${i}/fields/${j}/body`, true, d.kind === 'structure');
      }
    }
    if (parent.components) checkFormula(parent.components, fields, `${p}/parents/components`, d.kind === 'structure');
  }
  for (const f of d.fields) {checkFieldMetadata(f); checkLogical(f.body, fields, `${p}/fields/body`, true, ['structure', 'inductive'].includes(d.kind));}
}
function formulaFallback(f: Value): boolean {
  const fragmentFallback = (x: Value): boolean => x.kind === 'fallback' || (x.children?.some(fragmentFallback) ?? false);
  const partFallback = (x: Value) => x.leanFallback !== null || x.fragments.some(fragmentFallback);
  return partFallback(f) || !!(f.equation && (partFallback(f.equation.lhs) || partFallback(f.equation.rhs)));
}
function logicalFallback(n: Value): boolean {
  switch (n.kind) {
    case 'formula': return formulaFallback(n.expr);
    case 'group': return n.children.some(logicalFallback);
    case 'assumption': return n.premises.some(logicalFallback) || logicalFallback(n.body);
    default: return n.bindings.some((b: Value) => formulaFallback(b.formula)) || logicalFallback(n.body);
  }
}
function declarationFallback(d: Value, version: number): boolean {
  if (version < 3) {
    // Preserve the exact acceptance/accounting semantics of historical packets.
    const common = (d.signature && formulaFallback(d.signature)) || d.context.some((b: Value) => formulaFallback(b.formula));
    if (d.kind === 'literal') return !!((d.signature && formulaFallback(d.signature)) || (d.writtenAs && formulaFallback(d.writtenAs)));
    if (!['structure', 'inductive'].includes(d.kind)) return !!(common || logicalFallback(d.displayBody) || (d.definitionLabel && d.lhs && formulaFallback(d.lhs)));
    return !!(common || d.fields.some((f: Value) => logicalFallback(f.body)) || d.parents.some((parent: Value) =>
      formulaFallback(parent.type) || (parent.components && formulaFallback(parent.components)) || parent.fields.some((f: Value) => logicalFallback(f.body))));
  }
  const intro = resolvedDeclarationIntroduction(d);
  const introductionFallback = !!((intro.signature && formulaFallback(intro.signature)) || (intro.lead && formulaFallback(intro.lead)));
  const common = introductionFallback || d.context.some((b: Value) => formulaFallback(b.formula));
  if (d.kind === 'literal') return !!(introductionFallback || (d.writtenAs && formulaFallback(d.writtenAs)));
  if (!['structure', 'inductive'].includes(d.kind)) return !!(common || logicalFallback(d.displayBody));
  return !!(common || d.fields.some((f: Value) => logicalFallback(f.body)) || d.parents.some((parent: Value) =>
    formulaFallback(parent.type) || (parent.components && formulaFallback(parent.components)) ||
    (parent.receiver && formulaFallback(parent.receiver)) || parent.fields.some((f: Value) => logicalFallback(f.body))));
}
function checkCoverage(plan: Value, declarations: Value[]): void {
  const c = plan.coverage, p = '$/coverage';
  const rendered: Value[] = [], fallback: Value[] = [], occurrences = new Set();
  for (const d of declarations) {
    require(d.occurrenceKey.length && !occurrences.has(d.occurrenceKey), p, 'duplicate or empty occurrence identity'); occurrences.add(d.occurrenceKey);
    (declarationFallback(d, plan.contractVersion) ? fallback : rendered).push({selectionKey: d.selectionKey, declarationId: d.id, occurrenceKey: d.occurrenceKey});
  }
  require(sameJson(c.rendered, rendered) && sameJson(c.fallback, fallback), p, 'coverage inventory does not describe emitted plan');
  const keys = new Set();
  if (!c.selectionKnown) require(!c.selected.length && !c.unavailable.length && !c.omitted.length, p, 'unknown selection inventory asserts selected entries');
  for (const s of c.selected) {
    require(s.key.length && !keys.has(s.key), p, 'duplicate or empty selection identity'); keys.add(s.key);
    const matches = [...rendered, ...fallback].filter(e => e.selectionKey === s.key);
    if (s.disposition === 'render') require(matches.length === 1 && (s.declarationId === null || matches[0].declarationId === s.declarationId), p, 'selection not emitted exactly once with its declaration');
    else require(matches.length === 0 && s.reason?.length, p, 'unavailable/omitted selection emitted or lacks reason');
  }
  if (c.selectionKnown) for (const d of declarations) require(keys.has(d.selectionKey), p, 'emitted declaration was not selected');
  require(sameJson(c.unavailable, c.selected.filter((s: Value) => s.disposition === 'unavailable')) &&
    sameJson(c.omitted, c.selected.filter((s: Value) => s.disposition === 'omitted')), p, 'selection disposition inventories disagree');
  require(c.accountingComplete === c.selectionKnown, p, 'incorrect completeness claim');
  require(sameJson(c.counts, {selected: c.selectionKnown ? c.selected.length : null, rendered: rendered.length, fallback: fallback.length,
    unavailable: c.unavailable.length, omitted: c.omitted.length}), `${p}/counts`, 'coverage counts disagree');
  for (const d of plan.diagnostics.entries) {
    require(d.code.length && d.message.length, '$/diagnostics', 'empty diagnostic code or message');
    if (d.occurrenceKey !== null) require(occurrences.has(d.occurrenceKey), '$/diagnostics', 'diagnostic references unknown occurrence');
    if (d.selectionKey !== null && c.selectionKnown) require(keys.has(d.selectionKey), '$/diagnostics', 'diagnostic references unknown selection');
  }
  for (const f of fallback) require(plan.diagnostics.entries.some((d: Value) => d.code === 'presentation.fallback' && d.occurrenceKey === f.occurrenceKey), '$/diagnostics', 'fallback occurrence lacks diagnostic');
}
/** Internal operation-local result, not an immutable cache or trust token.
 * Consume synchronously within the operation that called checkPlan. Public
 * entry points always check their own input, including previously seen objects.
 */
export interface CheckedPlan {
  plan: RenderPlan;
  declarations: PlannedDeclaration[];
}

export function checkPlan(value: unknown): CheckedPlan {
  const plan = value as Value;
  object(plan, '$');
  require(plan.schema === 3, '$/schema', 'Expected LeanPrint plan schema 3');
  require([1, 2, 3, 4, 5, 6].includes(plan.contractVersion), '$/contractVersion', 'Unsupported LeanPrint plan contract version');
  if (plan.contractVersion !== 1) require(!Object.hasOwn(plan, 'declarations'), '$/declarations', `Contract version ${plan.contractVersion} must not serialize a duplicate declaration index`);
  struct(plan.contractVersion === 1 ? {...topFields, declarations: array(declaration)}
    : plan.contractVersion === 6 ? {...topFields, blocks: array(v6Block)}
    : plan.contractVersion === 5 ? {...topFields, blocks: array(v5Block)}
    : plan.contractVersion === 4 ? {...topFields, blocks: array(v4Block)}
    : plan.contractVersion === 3 ? {...topFields, blocks: array(v3Block)} : topFields)(plan, '$');
  object(plan.assets.glyphs, '$/assets/glyphs');
  for (const [name, value] of Object.entries(plan.assets.glyphs))
    require(Array.from(name).length === 1 && typeof value === 'string',
      `$/assets/glyphs/${name}`, 'A mathematical glyph must map one character to TeX');
  const declarations: PlannedDeclaration[] = [];
  const visit = (blocks: Value[], p: string): void => blocks.forEach((b, i) => {
    const path = `${p}/${i}`;
    if (b.kind === 'declaration') {checkDeclaration(b.value, `${path}/value`, plan.contractVersion); declarations.push(b.value);}
    else if (b.kind === 'attachedDeclarations') {
      require(b.attachments.length > 0, path, 'Attached declarations need at least one attachment');
      checkDeclaration(b.owner, `${path}/owner`, plan.contractVersion);
      declarations.push(b.owner);
      b.attachments.forEach((attachment: Value, j: number) => {
        // Match Lean's trimAscii whitespace exactly.
        require(/[^ \t\r\n]/.test(attachment.caption), `${path}/attachments/${j}/caption`, 'Attachment caption must not be blank');
        checkDeclaration(attachment.declaration, `${path}/attachments/${j}/declaration`, plan.contractVersion);
        declarations.push(attachment.declaration);
      });
    }
    else if (b.kind === 'editorialGroup') {
      require(b.id.length > 0 && b.title.length > 0 && b.children.length >= 2,
        path, 'Editorial groups need an ID, title, and at least two declarations');
      b.children.forEach((child: Value, j: number) => require(child.kind === 'declaration',
        `${path}/children/${j}`, 'Editorial groups contain declarations only'));
      visit(b.children, `${path}/children`);
    }
    else if (b.kind === 'section' || b.kind === 'inclusion') visit(b.children, `${path}/children`);
    else if (b.kind === 'formula') {checkUndecorated(b.expr, `${path}/expr`); checkFormula(b.expr, new Set(), `${path}/expr`, true);}
    else if (b.kind === 'literal') checkSource(b.source, `${path}/source`);
  });
  visit(plan.blocks, '$/blocks');
  if (plan.contractVersion === 1) require(sameJson(plan.declarations, declarations), '$/declarations', 'flat declaration index contradicts ordered blocks');
  checkCoverage(plan, declarations);
  return {plan: plan as RenderPlan, declarations};
}
/** Validate in place, retaining object references. Call at each untrusted ingress;
 * no mutation-sensitive identity cache or implicit freezing is used. */
export function decodePlan(value: unknown): RenderPlan { return checkPlan(value).plan; }
export function validatePlan(value: unknown): asserts value is RenderPlan { decodePlan(value); }

/** Browser presentation v1 deliberately carries no canonical evidence. It is
 * produced only after canonical validation, and is never accepted by checkPlan.
 * Runtime validation checks the display contract; it cannot certify its origin. */
export interface PresentationPlan extends RenderPlan {
  format: 'leanprint-presentation'; presentationVersion: 1;
}
const presentationFormula = struct({tex: string, leanFallback: nullable(string), fragments: array(fragment),
  equation: nullable(equation), provenance: origin, references: array(string), display: bool, source: nullable(source)}, true);
const presentationBinding = struct({id: string, tex: string, formula: presentationFormula, typeTex: string,
  isProp: bool, role: string, bindingIds: array(string)}, true);
const presentationLogical: Check = tagged('kind', {
  formula: struct({kind: choice('formula'), expr: presentationFormula}, true),
  scope: struct({kind: choice('scope'), label: string, assumptions: bool, bindings: array(presentationBinding),
    continuation: string, body: lazy(() => presentationLogical), compactBody: bool, joinNextScope: bool}, true),
  assumption: struct({kind: choice('assumption'), label: string, bindings: array(presentationBinding),
    premises: array(lazy(() => presentationLogical)), continuation: string, body: lazy(() => presentationLogical)}, true),
  let: struct({kind: choice('let'), label: string, bindings: array(presentationBinding), body: lazy(() => presentationLogical)}, true),
  group: struct({kind: choice('group'), role: groupRole, label: string, children: array(lazy(() => presentationLogical))}, true),
});
// Explicit field sets keep the browser boundary closed to accidental evidence payloads.
const compactField = struct({id: string, name: string, binderId: nullable(string), doc: string, isProp: bool,
  body: presentationLogical, inlineCandidate: bool, sources: array(string), presentation: fieldPresentation});
const compactRelationship = struct({family: choice('Coe', 'CoeOut'), owner: string, parent: string, projection: string,
  sourceType: presentationFormula, targetType: presentationFormula, map: presentationFormula});
const {body: _body, logicalEvidence: _evidence, ...displayDeclarationFields} = declarationFields;
const compactDeclaration = struct({...displayDeclarationFields,
  context: array(presentationBinding), contextRows: array(struct({label: string, bindings: array(presentationBinding)})),
  displayBody: presentationLogical, equation: nullable(presentationFormula), signature: nullable(presentationFormula),
  lhs: nullable(presentationFormula), presentation: nullable(presentationLogical), writtenAs: nullable(presentationFormula),
  introduction: struct({signature: nullable(presentationFormula), lead: nullable(presentationFormula), label: string}),
  fields: array(compactField), parents: array(withOptional({name: string, type: presentationFormula,
    components: nullable(presentationFormula), fields: array(compactField)}, {receiver: presentationFormula})),
  fieldBindingIds: array(string), projectionRelationship: nullable(compactRelationship)});
const compactTop = struct({...topFields, contractVersion: choice(3, 4, 5, 6), format: choice('leanprint-presentation'),
  presentationVersion: choice(1), blocks: array(blockChecker(compactDeclaration, true, presentationFormula))});

/** A deterministic display projection. The full input is checked before any
 * evidence is removed; old canonical hosts continue to receive full plans. */
export function presentationOf(value: unknown): PresentationPlan {
  const {plan} = checkPlan(value);
  require([3, 4, 5, 6].includes(plan.contractVersion), '$/contractVersion', 'Presentation v1 requires canonical contract 3–6');
  const project = (v: Value): Value => {
    if (Array.isArray(v)) return v.map(project);
    if (!v || typeof v !== 'object') return v;
    const result: Value = {};
    for (const [key, child] of Object.entries(v)) {
      if (key === 'evidence' || key === 'logicalEvidence' || key === 'originalBinding' || (key === 'body' && v.logicalEvidence)) continue;
      result[key] = project(child);
    }
    if (v.originalBinding) result.bindingIds = [...new Set([v.originalBinding.id,
      ...v.originalBinding.sources.map((s: Value) => s?.id).filter((id: Value) => typeof id === 'string')].filter(Boolean))];
    if (v.logicalEvidence) {
      result.fieldBindingIds = [v.logicalEvidence.fields, ...v.logicalEvidence.parents.map((p: Value) => p.fields)]
        .flat().map((f: Value) => f.binderId).filter((id: Value) => id !== null);
      result.projectionRelationship = project(v.logicalEvidence.relationship ?? null);
    }
    return result;
  };
  return {...project(plan), format: 'leanprint-presentation', presentationVersion: 1};
}

export function checkPresentation(value: unknown): CheckedPlan {
  const plan = value as Value;
  compactTop(plan, '$');
  object(plan.assets.glyphs, '$/assets/glyphs');
  for (const [name, value] of Object.entries(plan.assets.glyphs))
    require(Array.from(name).length === 1 && typeof value === 'string', '$/assets/glyphs', 'Invalid mathematical glyph');
  const bindings = (items: Value[], initial: Set<string>, p: string): Set<string> => {
    const scope = new Set(initial);
    items.forEach((b, i) => {
      require((b.id === '' || b.bindingIds.includes(b.id)) && b.tex === b.formula.tex, p, 'Invalid presentation binding');
      for (const id of b.bindingIds) {
        require(id.length && !scope.has(id), p, 'Duplicate or empty presentation binder'); scope.add(id);
      }
      checkFormula(b.formula, scope, `${p}/${i}/formula`, true);
    });
    return scope;
  };
  const logical = (n: Value, scope: Set<string>, p: string): void => {
    if (n.kind === 'formula') {checkFormula(n.expr, scope, `${p}/expr`, true); return;}
    if (n.kind === 'group') {n.children.forEach((c: Value, i: number) => logical(c, scope, `${p}/children/${i}`)); return;}
    let next = scope;
    if (n.kind === 'assumption') {
      require(n.bindings.length === n.premises.length, p, 'Assumption premise/binding count mismatch');
      n.bindings.forEach((b: Value, i: number) => {
        logical(n.premises[i], next, `${p}/premises/${i}`);
        next = bindings([b], next, `${p}/bindings/${i}`);
      });
    } else next = bindings(n.bindings, next, `${p}/bindings`);
    logical(n.body, next, `${p}/body`);
  };
  const declarations: PlannedDeclaration[] = [];
  const declaration = (d: Value, p: string): void => {
    require(d.id.length && d.occurrenceKey.length, p, 'Empty declaration identity');
    const scope = bindings(d.context, new Set(), `${p}/context`);
    require(sameJson(d.contextRows.flatMap((r: Value) => r.bindings), d.context, true), p, 'Context rows disagree');
    const {projectionRelationship: _relationship, ...display} = d;
    checkNodeKeys(display, d.occurrenceKey, false);
    if (d.source) checkSource(d.source, `${p}/source`);
    for (const key of ['signature', 'lead']) if (d.introduction[key]) checkFormula(d.introduction[key], scope, `${p}/introduction/${key}`, true);
    if (d.kind === 'theorem' || d.kind === 'definition') logical(d.displayBody, scope, `${p}/displayBody`);
    if (d.kind === 'literal' && d.writtenAs) checkFormula(d.writtenAs, scope, `${p}/writtenAs`, true);
    const fields = new Set(scope);
    for (const id of d.fieldBindingIds) {
      require(id.length && !fields.has(id), `${p}/fieldBindingIds`, 'Duplicate or empty presentation field binder');
      fields.add(id);
    }
    const field = (f: Value, path: string): void => {
      require(f.binderId === null || d.fieldBindingIds.includes(f.binderId), path, 'Field binder missing from presentation inventory');
      logical(f.body, fields, path);
    };
    for (const parent of d.parents) {
      for (const key of ['type', 'components', 'receiver']) if (parent[key]) checkFormula(parent[key], fields, `${p}/parents/${key}`, true);
      for (const f of parent.fields) field(f, `${p}/parents/fields/${f.id}`);
    }
    for (const f of d.fields) field(f, `${p}/fields/${f.id}`);
    if (d.projectionRelationship) for (const key of ['sourceType', 'targetType', 'map'])
      checkFormula(d.projectionRelationship[key], scope, `${p}/projectionRelationship/${key}`, true);
    declarations.push(d);
  };
  const visit = (blocks: Value[], p: string): void => blocks.forEach((b, i) => {
    const path = `${p}/${i}`;
    if (b.kind === 'declaration') declaration(b.value, `${path}/value`);
    else if (b.kind === 'attachedDeclarations') {
      require(b.attachments.length, path, 'Empty attachments'); declaration(b.owner, `${path}/owner`);
      b.attachments.forEach((a: Value, j: number) => {
        require(/[^ \t\r\n]/.test(a.caption), path, 'Blank attachment caption'); declaration(a.declaration, `${path}/attachments/${j}`);
      });
    } else if (b.children) {
      if (b.kind === 'editorialGroup') require(b.id.length && b.title.length && b.children.length >= 2
        && b.children.every((c: Value) => c.kind === 'declaration'), path, 'Invalid editorial group');
      visit(b.children, `${path}/children`);
    } else if (b.kind === 'formula') checkFormula(b.expr, new Set(), `${path}/expr`, true);
    else if (b.kind === 'literal') checkSource(b.source, `${path}/source`);
  });
  visit(plan.blocks, '$/blocks'); checkCoverage(plan, declarations);
  return {plan, declarations};
}
/** Shared renderer ingress; canonical checks are never bypassed for full plans. */
export function checkRenderInput(value: unknown): CheckedPlan {
  return (value as Value)?.format === 'leanprint-presentation' ? checkPresentation(value) : checkPlan(value);
}
