import {READING_FLOW_CSS, REFERENCE_HIT_CSS} from './reading-flow.ts';
/** Pure HTML projection of a LeanPrint schema-3 plan.
 *
 * KaTeX is passed in by the caller so the same projection can run in a
 * browser, a static builder, or a test without owning the live transport.
 */
import type {NavigationContext, NavigationTarget} from './navigation.ts';
import {checkRenderInput, resolvedFieldPresentation, resolvedDeclarationIntroduction, type CheckedPlan, PlanContractError as RenderError} from './plan.ts';
export {declarationsOf, PlanContractError as RenderError} from './plan.ts';

export type TraceEvent = { kind: string; path: string; [key: string]: unknown };
export type MathRenderer = (tex: string, display: boolean, macros: Record<string, string>,
  allowedReferenceIds?: ReadonlySet<string>, allowStop?: boolean,
  allowedHrefs?: ReadonlySet<string>, allowedFragmentMarkers?: ReadonlyMap<string, string>) => string;
export interface RenderOptions {
  renderMath: MathRenderer;
  css?: string;
  interactiveReferences?: boolean;
  /** Host ownership metadata; semantic plan occurrence keys remain unchanged. */
  navigationContext?: Pick<NavigationContext, 'hostOccurrenceId' | 'hostRevision'>;
  resolveLink?: (target: NavigationTarget, context: NavigationContext) => string | null | undefined;
}
export interface RenderResult { html: string; trace: TraceEvent[] }
export const escapeHtml = (value: string): string => String(value).replace(/[&<>"']/g, c => ({
  '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;',
})[c]!);

const HTML_ANNOTATION = /\\(?:htmlData|htmlId|htmlClass|htmlStyle|href)\b/;

const continuedScopeLabel = (label: string): string => ({
  'For every': 'for every', 'There exists': 'there exists', 'There exist': 'there exist',
} as Record<string, string>)[label] ?? label;

function safeHref(value: string): string {
  const href = value.trim();
  if (!href || /[\s{}\\<>"']/.test(href) || /^(?:javascript|data|vbscript):/i.test(href)
      || (/^[A-Za-z][\w+.-]*:/.test(href) && !/^(?:https?|mailto):/i.test(href)))
    throw new RenderError('Navigation host returned an unsafe href');
  return href;
}

/** Encode only vetted structured fragments; no source TeX annotation parsing. */
export function referenceTex(fragments: any[],
  resolveLink?: (target: NavigationTarget, context: NavigationContext) => string | null | undefined,
  context: NavigationContext = {}, projectText: (tex: string) => string = tex => tex):
  {tex: string; plain: string; ids: Set<string>;
    markers: Map<string, string>; hasStop: boolean; hrefs: Set<string>} {
  const ids = new Set<string>();
  const markers = new Map<string, string>();
  const hrefs = new Set<string>();
  const links = new Map<any, string | null>();
  const ordinals = new Map<any, string>();
  let hasStop = false;
  const scan = (items: any[]): void => {
    for (const item of items) {
      if (item?.kind === 'text' && typeof item.tex === 'string') {
        if (HTML_ANNOTATION.test(item.tex))
          throw new RenderError('Untrusted HTML annotation in mathematical text fragment');
      } else if (item?.kind === 'reference' && Array.isArray(item.children)) {
        const id = item.target?.id;
        if (typeof id !== 'string' || !/^[0-9_]+$/.test(id))
          throw new RenderError('Invalid structured reference ID');
        ids.add(id);
        const ordinal = String(markers.size);
        markers.set(ordinal, id);
        ordinals.set(item, ordinal);
        const href = resolveLink?.(item.target as NavigationTarget, context);
        links.set(item, href == null ? null : safeHref(href));
        scan(item.children);
      } else if (item?.kind === 'group' && Array.isArray(item.children)) {
        hasStop = true;
        scan(item.children);
      } else if (item?.kind === 'fallback' && typeof item.tex === 'string'
          && typeof item.generatedLean === 'string') {
        if (HTML_ANNOTATION.test(item.tex))
          throw new RenderError('Untrusted HTML annotation in mathematical fallback fragment');
        hasStop = true;
      } else throw new RenderError('Invalid mathematical reference fragment');
    }
  };
  scan(fragments);
  const hasOwnershipBoundary = (items: any[]) => items.some(item =>
    item?.kind === 'reference' || item?.kind === 'group' || item?.kind === 'fallback');
  // A complete simple text fragment can be linked inside a parent reference
  // whose children have their own owners. TeX command/brace fragments stay
  // unlinked to avoid changing how KaTeX parses the surrounding expression.
  const linkableText = /^[\p{L}\p{N}\s()[\]+\-*=<>.,;:!?|]+$/u;
  const link = (href: string, tex: string): string => {
    hrefs.add(href);
    return `\\href{${href}}{${tex}}`;
  };
  const visit = (items: any[], ownerHref: string | null = null): {tex: string; plain: string} => {
    let tex = '', plain = '';
    for (const item of items) {
      if (item?.kind === 'text' && typeof item.tex === 'string') {
        const shown = projectText(item.tex);
        tex += ownerHref && linkableText.test(item.tex) ? link(ownerHref, shown) : shown;
        plain += item.tex;
      } else if (item?.kind === 'reference' && Array.isArray(item.children)) {
        const id = item.target?.id;
        const href = links.get(item) ?? null;
        const boundary = hasOwnershipBoundary(item.children);
        const child = visit(item.children, boundary ? href : null);
        const wrapped = `\\htmlData{lean-ref=${id},lean-frag=${ordinals.get(item)}}{${child.tex}}`;
        tex += href && !boundary ? link(href, wrapped) : wrapped;
        plain += child.plain;
      } else if (item?.kind === 'group' && Array.isArray(item.children)) {
        const child = visit(item.children);
        tex += `\\htmlData{lean-stop=1}{${child.tex}}`;
        plain += child.plain;
      } else if (item?.kind === 'fallback' && typeof item.tex === 'string'
          && typeof item.generatedLean === 'string') {
        tex += `\\htmlData{lean-stop=1}{${item.tex}}`;
        plain += item.tex;
      } else {
        throw new RenderError('Invalid mathematical reference fragment');
      }
    }
    return {tex, plain};
  };
  return {...visit(fragments), ids, markers, hasStop, hrefs};
}

/** A renderer never follows expr arguments or reinterprets a connective. */
export function renderPlan(plan: unknown, options: RenderOptions): RenderResult {
  return renderCheckedPlan(checkRenderInput(plan), options);
}

/** Internal continuation of a checked synchronous operation. This is not a
 * package entry point and must not be used to cache validation across edits. */
export function renderCheckedPlan(checked: CheckedPlan, options: RenderOptions): RenderResult {
  const plan: any = checked.plan;
  const declarations = checked.declarations;
  if (!options?.renderMath) throw new RenderError('A KaTeX renderer is required');
  const macros = plan.assets?.htmlMacros ?? {};
  if (typeof macros !== 'object' || Array.isArray(macros)) throw new RenderError('Invalid HTML macro asset map');
  const validMacros: Record<string, string> = {};
  for (const [name, value] of Object.entries(macros)) {
    if (!/^\\[A-Za-z]+$/.test(name) || typeof value !== 'string') throw new RenderError(`Invalid KaTeX macro ${name}`);
    if ((options.interactiveReferences || options.resolveLink) && HTML_ANNOTATION.test(value))
      throw new RenderError(`Untrusted HTML annotation in KaTeX macro ${name}`);
    validMacros[name] = value;
  }
  const glyphs = plan.assets?.glyphs ?? {};
  const registeredGlyphs = new Map<string, string>();
  for (const [name, value] of Object.entries(glyphs as Record<string, string>)) {
    if (HTML_ANNOTATION.test(value))
      throw new RenderError(`Untrusted HTML annotation in mathematical glyph ${name}`);
    registeredGlyphs.set(name, value);
  }
  const mathGlyphs = (tex: string): string => {
    const chars = Array.from(tex);
    const pieces: string[] = [];
    for (let i = 0; i < chars.length; i++) {
      const char = chars[i];
      if (char === '\\' && i + 1 < chars.length) {
        pieces.push(char);
        const next = chars[++i];
        pieces.push(next);
        if (/^[A-Za-z]$/.test(next)) {
          while (i + 1 < chars.length && /^[A-Za-z]$/.test(chars[i + 1]))
            pieces.push(chars[++i]);
        }
      } else {
        pieces.push(registeredGlyphs.get(char) ?? char);
      }
    }
    return pieces.join('');
  };
  const trace: TraceEvent[] = [];
  let currentMacros = validMacros;
  let currentDeclaration: {id: string; occurrenceKey: string} | null = null;
  let declarationCount = 0;
  const math = (expr: any, display: boolean, path: string): string => {
    const tex = typeof expr === 'string' ? expr : typeof expr?.tex === 'string' ? expr.tex : '';
    const leanFallback = typeof expr?.leanFallback === 'string' ? expr.leanFallback : null;
    const equation = expr?.equation && typeof expr.equation === 'object' ? expr.equation : null;
    if (!tex && leanFallback === null && !equation)
      throw new RenderError(`Missing or unresolved mathematical presentation at ${path}`);
    const event: TraceEvent = {kind: 'formula', path, tex, leanFallback};
    if (equation) event.equation = Object.fromEntries(['lhs', 'rhs'].map(side => [side, {
      tex: equation[side]?.tex ?? '', leanFallback: equation[side]?.leanFallback ?? null,
    }]));
    trace.push(event);
    const renderPart = (part: any, partDisplay: boolean): string => {
      const partTex = typeof part?.tex === 'string' ? part.tex : '';
      const fallback = typeof part?.leanFallback === 'string' ? part.leanFallback : null;
      if (!partTex && fallback === null)
        throw new RenderError(`Missing or unresolved mathematical presentation at ${path}`);
      const hasFragments = Array.isArray(part?.fragments) && part.fragments.length > 0;
      const fragments = hasFragments ? ` data-math-fragments="${escapeHtml(JSON.stringify(part.fragments))}"` : '';
      const context: NavigationContext = {...options.navigationContext, declarationId: currentDeclaration?.id ?? null,
        occurrenceKey: currentDeclaration?.occurrenceKey ?? null, formulaPath: path,
        formulaNodeKey: part?.nodeKey ?? expr?.nodeKey ?? null,
        source: part?.source ?? expr?.source ?? null};
      const contextAttribute = hasFragments ? ` data-math-context="${escapeHtml(JSON.stringify(context))}"` : '';
      const tag = partDisplay ? 'div' : 'span';
      if (fallback !== null) {
        const source = `<code class="lean-fallback${partDisplay ? ' display' : ''}">${escapeHtml(fallback)}</code>`;
        return fragments ? `<${tag} class="math-with-fragments"${fragments}${contextAttribute}>${source}</${tag}>` : source;
      }
      // KaTeX mutates its macro dictionary while expanding; scope every formula.
      const reference = hasFragments && (options.interactiveReferences || options.resolveLink)
        ? referenceTex(part.fragments, options.resolveLink, context, mathGlyphs) : null;
      if (reference && reference.plain !== partTex)
        throw new RenderError(`Reference fragments do not match formula TeX at ${path}`);
      const rendered = options.renderMath(reference?.tex ?? mathGlyphs(partTex), partDisplay, {...currentMacros},
        reference?.ids, reference?.hasStop, reference?.hrefs, reference?.markers);
      return fragments ? `<${tag} class="math-with-fragments"${fragments}${contextAttribute}>${rendered}</${tag}>` : rendered;
    };
    if (equation) return `<div class="equation-parts">${renderPart(equation.lhs, false)}<span class="equation-sign">${options.renderMath('\\mathrel{:=}', false, {...currentMacros})}</span>${renderPart(equation.rhs, false)}</div>`;
    return renderPart(expr, display);
  };
  const prose = (value: string): string => {
    const tokens = /(`[^`]+`|(?<!\\)\*\*(?=\S)[\s\S]*?\*\*|(?<!\\)\$\$(?:\\.|[^\\])*?\$\$|(?<![\\$])\$(?!\$)(?:\\.|[^\\$])*?\$(?!\$))/g;
    return value.split(tokens).map((part, i) => {
      if (i % 2 === 0) return escapeHtml(part).replace(/\n\n+/g, '</p><p>');
      if (part.startsWith('`')) return `<code>${escapeHtml(part.slice(1, -1))}</code>`;
      if (part.startsWith('**')) return `<strong>${prose(part.slice(2, -2))}</strong>`;
      const display = part.startsWith('$$');
      const tex = part.slice(display ? 2 : 1, display ? -2 : -1);
      return options.renderMath(mathGlyphs(tex), display, {...currentMacros});
    }).join('');
  };
  const logical = (node: any, path: string, inline = false, continued = false): string => {
    switch (node?.kind) {
      case 'formula':
        return `<div class="formula">${math(node.expr, !inline, `${path}/expr`)}</div>`;
      case 'let': {
        trace.push({kind: 'let', path, label: node.label, binderIds: node.bindings.map((b: any) => b.id)});
        const bindings = node.bindings.map((b: any, i: number) => math(b.formula, false, `${path}/binding/${i}`));
        return `<p class="logic-binders"><span class="logic-word">${escapeHtml(node.label)}</span> ${bindings.map((b: string, i: number) => (i === 0 ? '' : i === bindings.length - 1 ? '<span class="math-separator"> and </span>' : '<span class="math-separator">, </span>') + b).join('')}</p>${logical(node.body, `${path}/body`)}`;
      }
      case 'assumption': {
        trace.push({kind: 'assumption', path, label: node.label,
          continuation: node.continuation, binderIds: node.bindings.map((b: any) => b.id)});
        const premises = node.premises.map((premise: any, i: number) =>
          logical(premise, `${path}/premise/${i}`)).join('');
        const continuation = node.continuation
          ? `<p class="logic-continuation">${escapeHtml(node.continuation)}</p>` : '';
        return `<section class="logic-assumption"><p class="logic-binders"><span class="logic-word">${escapeHtml(node.label)}</span></p><div class="assumption-premises">${premises}</div>${continuation}<div class="logic-body">${logical(node.body, `${path}/body`)}</div></section>`;
      }
      case 'scope': {
        trace.push({kind: 'scope', path, label: node.label, continuation: node.continuation,
          binderIds: node.bindings.map((b: any) => b.id)});
        const bindings = node.bindings.map((b: any, i: number) => math(b.formula, false, `${path}/binding/${i}`));
        const conditionList = Boolean(node.continuation) && node.body?.kind === 'group' && node.body.role === 'sequence';
        const continuation = node.continuation
          ? `${continued && conditionList ? '<span class="scope-separator">,</span>' : ''} <span class="logic-continuation">${escapeHtml(node.continuation)}</span>` : '';
        // A compact quantified sentence still needs a grammatical boundary.
        // Explicit continuations ("such that", "satisfying", …) own that boundary.
        const separator = conditionList ? '<span class="scope-separator">:</span>' : node.continuation ? '' : node.joinNextScope
          ? '<span class="scope-separator">;</span>' : node.compactBody
          ? '<span class="scope-separator">,</span>' : '';
        return `<section class="logic-scope${node.compactBody ? ' compact-body' : ''}${node.joinNextScope ? ' joined-scope' : ''}"><p class="logic-binders"><span class="logic-word">${escapeHtml(continued ? continuedScopeLabel(node.label) : node.label)}</span> ${bindings.map((b: string, i: number) => (i === 0 ? '' : i === bindings.length - 1 ? '<span class="math-separator"> and </span>' : '<span class="math-separator">, </span>') + b).join('')}${continuation}${separator}</p><div class="logic-body">${logical(node.body, `${path}/body`, false, node.joinNextScope)}</div></section>`;
      }
      case 'group': {
        if (!['sequence', 'alternatives', 'equivalence'].includes(node.role) || !Array.isArray(node.children) || !node.children.length)
          throw new RenderError(`Unsupported group at ${path}`);
        trace.push({kind: 'group', path, role: node.role, label: node.label});
        return `<section class="logic-group" data-role="${escapeHtml(node.role)}"><div class="logic-label">${escapeHtml(node.label)}</div><ol class="logic-branches">${node.children.map((child: any, i: number) => `<li class="logic-branch">${logical(child, `${path}/child/${i}`)}</li>`).join('')}</ol></section>`;
      }
      default:
        throw new RenderError(`Unsupported logical node at ${path}: ${node?.kind}`);
    }
  };
  const context = (rows: any[], path: string): string => rows.map((row, i) =>
    `<div class="declaration-context"><span class="logic-label">${escapeHtml(row.label)}</span>${row.bindings.map((b: any, j: number) => `<span>${math(b.formula, false, `${path}/${i}/binding/${j}`)}</span>`).join('')}</div>`).join('');
  const field = (value: any, path: string): string => {
    trace.push({kind: 'field', path, id: value.id});
    const selected = resolvedFieldPresentation(value);
    const heading = selected.caption ? `<h3>${escapeHtml(selected.caption)}</h3>` : '';
    const doc = selected.description ? `<p class="field-doc">${prose(selected.description)}</p>` : '';
    const introduction = selected.caption && selected.description
      ? `<p class="field-introduction"><span class="field-name">${escapeHtml(selected.caption)}:</span> ${prose(selected.description)}</p>`
      : heading + doc;
    return `<section class="structure-field${value.inlineCandidate ? ' field-inline' : ''}" data-field-id="${escapeHtml(value.id)}">${introduction}<div class="field-body">${logical(value.body, `${path}/body`, value.inlineCandidate === true)}</div></section>`;
  };
  const declaration = (d: any, path: string, grouped = false, caption?: string,
    attachments?: () => string): string => {
    declarationCount++;
    const occurrenceKey = d.occurrenceKey ?? d.id;
    currentDeclaration = {id: d.id, occurrenceKey};
    trace.push({kind: 'declaration', path, id: d.id, occurrenceKey});
    const scopedMacros: Record<string, string> = {...validMacros};
    for (const [name, value] of Object.entries(d.htmlMacros ?? {})) {
      if (!/^\\[A-Za-z]+$/.test(name) || typeof value !== 'string') throw new RenderError(`Invalid declaration KaTeX macro ${name}`);
      if ((options.interactiveReferences || options.resolveLink) && HTML_ANNOTATION.test(value))
        throw new RenderError(`Untrusted HTML annotation in declaration KaTeX macro ${name}`);
      scopedMacros[name] = value;
    }
    currentMacros = scopedMacros;
    const intro = resolvedDeclarationIntroduction(d);
    const signature = intro.signature ? `<div class="declaration-signature"><span>Notation</span> ${math(intro.signature, false, `${path}/introduction/signature`)}</div>` : '';
    const lead = intro.lead ? `<div class="formula">${math(intro.lead, true, `${path}/introduction/lead`)}</div>` : '';
    const introduction = lead + (intro.label ? `<p class="means">${escapeHtml(intro.label)}</p>` : '');
    let body = '';
    if (d.kind === 'literal') {
      body = introduction;
      if (d.writtenAs) body += `<div class="formula">${math(d.writtenAs, true, `${path}/writtenAs`)}</div>`;
      if (d.source) body += `<pre class="notation-source">${escapeHtml(d.source.text)}</pre>`;
    } else if (d.kind === 'theorem') {
      body = context(d.contextRows, `${path}/context`)
        + introduction + logical(d.displayBody, `${path}/displayBody`);
    } else if (d.kind === 'definition') {
      body = context(d.contextRows, `${path}/context`) + introduction;
      body += logical(d.displayBody, `${path}/displayBody`);
    } else if (d.kind === 'inductive') {
      body = context(d.contextRows, `${path}/context`) + introduction;
      body += `<ol>${d.fields.map((f: any, i: number) => `<li>${field(f, `${path}/constructor/${i}`)}</li>`).join('')}</ol>`;
    } else if (d.kind === 'structure') {
      body = context(d.contextRows, `${path}/context`) + introduction;
      for (const [i, parent] of d.parents.entries()) {
        body += `<section class="structure-parent"><p class="parent-heading logic-word">Extends ${math(parent.type, false, `${path}/parent/${i}/type`)}`;
        if (parent.receiver) body += ` as ${math(parent.receiver, false, `${path}/parent/${i}/receiver`)}`;
        if (parent.components) body += ` with old fields ${math(parent.components, false, `${path}/parent/${i}/components`)}`;
        body += '</p>';
        if (parent.fields.length) {
          body += '<div class="inherited-fields"><p class="logic-word">Inherited fields</p>';
          body += parent.fields.map((f: any, j: number) => field(f, `${path}/parent/${i}/field/${j}`)).join('');
          body += '</div>';
        }
        body += '</section>';
      }
      if (d.fields.length) body += `<p class="structure-fields-label logic-word">${escapeHtml(d.fieldsLabel ?? '')}</p>`;
      body += d.fields.map((f: any, i: number) => field(f, `${path}/field/${i}`)).join('');
    } else {
      throw new RenderError(`Unsupported declaration kind: ${d.kind}`);
    }
    const doc = d.doc ? `<p class="declaration-doc">${prose(d.doc)}</p>` : '';
    const source = d.source ? `<details class="lean-source"><summary>Lean source</summary><pre>${escapeHtml(d.source.text)}</pre></details>`
      : d.leanType ? `<details class="lean-source"><summary>Lean type</summary><pre>${escapeHtml(d.leanType)}</pre></details>` : '';
    currentMacros = validMacros;
    currentDeclaration = null;
    const heading = caption !== undefined
      ? `<div class="declaration-heading attachment-heading"><h3>${escapeHtml(caption)}</h3></div>`
      : grouped
      ? `<div class="declaration-heading grouped"><span class="declaration-kind">Lean ${escapeHtml(d.id.split('.').at(-1) ?? d.id)}</span></div>`
      : `<div class="declaration-heading"><div class="declaration-kind">${escapeHtml(d.kind)}${d.hasSorry ? ' · contains a proof placeholder' : ''}</div><h2>${escapeHtml(d.title)}</h2></div>`;
    const attached = attachments ? `<div class="declaration-attachments">${attachments()}</div>` : '';
    return `<section class="leanprint-declaration${grouped ? ' grouped' : ''}${caption !== undefined ? ' declaration-attachment' : ''}${attachments ? ' attached-declarations' : ''}" id="decl-${escapeHtml(occurrenceKey)}" data-declaration-id="${escapeHtml(d.id)}" data-occurrence-key="${escapeHtml(occurrenceKey)}">${heading}${doc}${signature}${body}${source}${attached}</section>`;
  };
  const block = (value: any, path: string, grouped = false): string => {
    switch (value?.kind) {
      case 'declaration': return declaration(value.value, `${path}/declaration`, grouped);
      case 'attachedDeclarations': return declaration(value.owner, `${path}/owner/declaration`, false, undefined,
        () => value.attachments.map((attachment: any, i: number) => declaration(attachment.declaration,
          `${path}/attachment/${i}/declaration`, false, attachment.caption)).join(''));
      case 'section': {
        const level = Math.min(6, Math.max(1, value.level + 1));
        return `<section class="document-section" id="${escapeHtml(value.id)}"><h${level}>${escapeHtml(value.title)}</h${level}>${value.children.map((c: any, i: number) => block(c, `${path}/child/${i}`)).join('')}</section>`;
      }
      case 'editorialGroup': return `<section class="editorial-group" data-group-id="${escapeHtml(value.id)}"><h3>${escapeHtml(value.title)}</h3>${value.note ? `<p class="section-prose">${prose(value.note)}</p>` : ''}${value.children.map((c: any, i: number) => block(c, `${path}/child/${i}`, true)).join('')}</section>`;
      case 'inclusion': return `<section class="document-inclusion" data-inclusion-id="${escapeHtml(value.id)}">${value.children.map((c: any, i: number) => block(c, `${path}/child/${i}`)).join('')}</section>`;
      case 'paragraph': return `<p class="section-prose">${prose(value.text)}</p>`;
      case 'formula': return `<div class="formula">${math(value.expr, true, `${path}/expr`)}</div>`;
      case 'literal': return `<pre class="notation-source">${escapeHtml(value.source.text)}</pre>`;
      default: throw new RenderError(`Unsupported document block at ${path}: ${value?.kind}`);
    }
  };
  const contents = plan.blocks.map((b: any, i: number) => block(b, `block/${i}`)).join('');
  if (declarationCount !== declarations.length)
    throw new RenderError('Declaration traversal does not match ordered blocks');
  const css = options.css ?? '';
  const html = `<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>${escapeHtml(plan.title)}</title><style>${css}</style><style>${BASE_CSS}${CONTAINMENT_CSS}${LOGICAL_PROSE_CSS}${FORMULA_REFLOW_CSS}</style></head><body><main class="leanprint-document"><h1>${escapeHtml(plan.title)}</h1>${contents}</main></body></html>`;
  return {html, trace};
}

// Both KaTeX display boxes follow the formula's alignment. The inner box has
// its own centering rule, which otherwise detaches formulas from list markers.
const BASE_CSS = `body{font:16px/1.5 system-ui,sans-serif;color:#34343a;margin:0;background:#fff}.leanprint-document{max-width:70rem;margin:auto;padding:2rem}.leanprint-document h1,.declaration-heading h2{overflow-wrap:anywhere}.leanprint-declaration{margin:1.5rem 0;padding:.5rem 0;border-top:1px solid #d6d6dc}.editorial-group{margin:1.5rem 0}.editorial-group>h3{font-size:1.2em;margin:0 0 .4rem}.editorial-group>.leanprint-declaration.grouped{margin:.6rem 0;border-top:0}.declaration-kind,.logic-label,.means{color:#696970;font-size:.9em}.declaration-heading h2{margin:.2rem 0}.logic-scope,.logic-assumption{border-left:1px solid #d6d6dc;margin:.5rem 0;padding-left:.8rem}.logic-scope .logic-scope,.logic-scope .logic-assumption,.logic-assumption .logic-scope,.logic-assumption .logic-assumption{border-left:0;padding-left:0}.logic-binders{margin:.4rem 0}.logic-body{padding-left:.25rem}.assumption-premises{padding-left:.25rem}.logic-assumption>.logic-continuation{margin:.35rem 0;color:#696970}.logic-scope.compact-body{display:flex;flex-wrap:wrap;align-items:baseline;column-gap:.6rem}.logic-scope.compact-body>.logic-body{min-width:0;flex:1 1 auto}.logic-scope.compact-body>.logic-body>.formula .katex-display{display:inline-block;margin:0}.logic-scope.joined-scope{display:flex;flex-wrap:wrap;align-items:baseline;column-gap:.6rem}.logic-scope.joined-scope>.logic-body,.logic-scope.joined-scope>.logic-body>.logic-scope,.logic-scope.joined-scope>.logic-body>.logic-scope>.logic-body{display:contents}.logic-scope.joined-scope .logic-binders{margin:.1rem 0}.logic-scope.joined-scope .formula{min-width:0}.logic-scope.joined-scope .formula .katex-display{display:inline-block;margin:0}.logic-branches{padding-left:1.4rem}.logic-branch{margin:.4rem 0}.formula{overflow-x:auto}.formula .katex-display{text-align:left;margin:.3rem 0}.formula .katex-display>.katex{text-align:inherit}.equation-parts{display:flex;align-items:baseline;gap:.4em;flex-wrap:wrap}.declaration-context{display:flex;gap:.5rem 1rem;flex-wrap:wrap}.structure-field{padding:.5rem 0;border-top:1px solid #d6d6dc}.structure-field>h3,.field-name{color:#1565a9;font-family:system-ui,sans-serif;font-weight:400;font-size:1em;margin:.3rem 0}.structure-field.field-inline{display:flex;gap:.6rem;align-items:baseline;flex-wrap:wrap}.structure-field.field-inline>.field-body{flex:0 1 auto;min-width:0}.structure-field.field-inline>.field-doc,.structure-field>.field-introduction{flex-basis:100%;margin:.3rem 0}.structure-field.field-inline>.field-body>.formula .katex-display{display:inline-block;margin:0}.structure-parent{margin:.5rem 0}.lean-fallback{white-space:pre-wrap}.lean-source pre,.notation-source{overflow:auto;white-space:pre-wrap}`;

// A flex row's min-content width can otherwise pull deeply nested mathematics
// beyond the page. Keep that content inside a horizontally scrollable owner.
const CONTAINMENT_CSS = `.attached-declarations>.declaration-attachments{margin-top:.5rem}.declaration-attachments>.declaration-attachment{margin:.5rem 0;border-top:0}.attachment-heading h3{font-size:1em;margin:.3rem 0;overflow-wrap:anywhere}.declaration-attachments{min-width:0;max-width:100%;box-sizing:border-box}.logic-binders,.declaration-context,.declaration-signature,.structure-parent{min-width:0;max-width:100%;overflow-x:auto}.logic-scope,.logic-assumption,.logic-body,.logic-group,.logic-branches,.logic-branch,.structure-field{min-width:0;max-width:100%;box-sizing:border-box}.equation-parts,.math-with-fragments{min-width:0;max-width:100%;overflow-x:auto;box-sizing:border-box}.logic-body{overflow-x:auto}.declaration-doc code{overflow-wrap:anywhere}`;

// Logic belongs to the mathematical statement; editorial context labels retain
// the host's muted sans-serif treatment.
const LOGICAL_PROSE_CSS = `.logic-word,.logic-continuation,.logic-group>.logic-label{font-family:serif;font-size:1em;font-weight:400;color:inherit}.logic-assumption>.logic-continuation{color:inherit}.field-introduction,.field-doc{color:#696970}`;

// KaTeX supplies unbreakable atoms with legal breaks between top-level
// relations and binary operators. Permit those breaks in display formulas too;
// never split a fraction, script or fenced subexpression by CSS guessing.
const FORMULA_REFLOW_CSS = READING_FLOW_CSS + REFERENCE_HIT_CSS + `.formula .katex-base.leanprint-wrap{display:inline;white-space:normal}.formula .katex-display>.katex{white-space:normal}.formula .katex-display>.katex>.katex-html{white-space:normal;text-wrap:pretty}.formula .katex-display .katex-base{margin-block:.18em}.logic-binders>.katex-display{display:inline-block;vertical-align:baseline;margin:.1em 0}.logic-binders>.math-with-fragments{vertical-align:baseline}.logic-binders .katex-display{margin:.1em 0}.scope-separator{margin-left:.05em}`;
