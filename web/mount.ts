/** Opt-in browser mounts for host-owned LeanPrint plan instances.
 * Hosts own containers, revision identity and actions; rendering is the same
 * pure projection used by standalone HTML.
 */
import katex from 'katex';
import {renderCheckedPlan, type renderPlan} from './render.ts';
import {checkRenderInput, type CheckedPlan, PlanContractError} from './plan.ts';
import {katexRenderer} from './katex.ts';
import {attachNavigation, type NavigationBindings, type NavigationContext} from './navigation.ts';
export {declarationsOf} from './plan.ts';

declare const __LEANPRINT_KATEX_CSS__: string;

export interface MountOptions extends NavigationBindings {
  css?: string;
  /** The standalone title is redundant in a declaration panel. */
  showDocumentTitle?: boolean;
}
export interface MountedPlan {
  readonly root: HTMLElement;
  readonly trace: ReturnType<typeof renderPlan>['trace'];
  dispose(): void;
}
export interface DeclarationMountInput {
  /** Stable host position, independent of semantic declaration/plan identity. */
  occurrenceId: string;
  /** Immutable host revision: equal revisions promise equal presentation data. */
  revision: string | number;
  /** Canonical schema-3 packet with exactly one top-level declaration block. */
  plan: unknown;
}
export interface MountedDeclaration extends MountedPlan {
  readonly occurrenceId: string;
  readonly revision: string | number;
  /** Fully validates first. Equal revisions preserve the entire mounted DOM. */
  update(input: DeclarationMountInput): void;
}

const active = new WeakMap<HTMLElement, () => void>();
const sharedSheets = new WeakMap<Document, Map<string, CSSStyleSheet>>();

/** Reference spans are transparent to mathematics, but KaTeX's ordinary
 * top-level line breaker stops at them. Restore the same break opportunities
 * through these wrappers, without entering a fraction, script, or array.
 * Inside ordinary parentheses, only explicit TeX allowbreak is honored.
 * No symbol, reference owner, mathematical text, or source data is changed. */
function wrapReferencedMath(root: Element): void {
  for (const base of root.querySelectorAll(':is(.formula,.logic-binders,.declaration-signature) .katex-html > .katex-base')) {
    let depth = 0;
    let breaks = 0;
    const atoms: Element[] = [];
    const visit = (parent: Element): void => {
      for (const node of [...parent.children]) {
        if (node.classList.contains('enclosing') || node.tagName === 'A') {
          visit(node);
          continue;
        }
        atoms.push(node);
      }
    };
    visit(base);
    for (let i = 0; i < atoms.length; i++) {
      const node = atoms[i];
      if (node.classList.contains('mopen')) depth++;
      else if (node.classList.contains('mclose')) depth = Math.max(0, depth - 1);
      if ((depth !== 0 && !node.classList.contains('allowbreak')) || !(node.classList.contains('mrel') ||
          node.classList.contains('mbin') || node.classList.contains('allowbreak'))) continue;
      let end = node, prohibited = false;
      // Keep post-operator glue on its line, respecting explicit TeX nobreak.
      while (i + 1 < atoms.length && atoms[i + 1].classList.contains('mspace') &&
          !atoms[i + 1].classList.contains('katex-newline')) {
        end = atoms[++i];
        prohibited ||= end.classList.contains('nobreak');
      }
      if (!prohibited) {
        end.after(root.ownerDocument.createElement('wbr'));
        breaks++;
      }
    }
    if (breaks) base.classList.add('leanprint-wrap');
  }
}

function sharedSheet(document: Document, css: string): CSSStyleSheet | null {
  // Constructed stylesheets belong to one document and cannot be adopted by
  // another document, even when both frames use the same runtime instance.
  const Sheet = document.defaultView?.CSSStyleSheet;
  if (!Sheet) return null;
  let sheets = sharedSheets.get(document);
  if (!sheets) { sheets = new Map(); sharedSheets.set(document, sheets); }
  const cached = sheets.get(css);
  if (cached) return cached;
  try {
    const sheet = new Sheet();
    sheet.replaceSync(css);
    sheets.set(css, sheet);
    return sheet;
  } catch { return null; }
}

function prepare(container: HTMLElement, checked: CheckedPlan, options: MountOptions,
  navigationContext?: Pick<NavigationContext, 'hostOccurrenceId' | 'hostRevision'>) {
  const css = options.css ?? (typeof __LEANPRINT_KATEX_CSS__ === 'string' ? __LEANPRINT_KATEX_CSS__ : '');
  const result = renderCheckedPlan(checked, {css, interactiveReferences: true, navigationContext,
    resolveLink: options.resolveLink, renderMath: katexRenderer(katex)});
  const parsed = new DOMParser().parseFromString(result.html, 'text/html');
  const main = parsed.querySelector('main.leanprint-document');
  if (!main) throw new Error('LeanPrint renderer did not return a document root');
  if (!options.showDocumentTitle && main.firstElementChild?.tagName === 'H1')
    main.firstElementChild.remove();
  wrapReferencedMath(main);
  const cssText = [...parsed.querySelectorAll('head style')].map(node => node.textContent ?? '').join('\n');
  return {root: container.ownerDocument.importNode(main, true) as HTMLElement,
    trace: result.trace, cssText};
}

function install(container: HTMLElement, prepared: ReturnType<typeof prepare>, options: MountOptions) {
  active.get(container)?.();
  const shadow = container.shadowRoot ?? container.attachShadow({mode: 'open'});
  const originalSheets = 'adoptedStyleSheets' in shadow ? [...shadow.adoptedStyleSheets] : [];
  const sheet = 'adoptedStyleSheets' in shadow ? sharedSheet(container.ownerDocument, prepared.cssText) : null;
  let style: HTMLStyleElement | undefined;
  if (sheet) shadow.adoptedStyleSheets = [...originalSheets, sheet];
  else {
    style = container.ownerDocument.createElement('style');
    style.textContent = prepared.cssText;
  }
  shadow.replaceChildren(...(style ? [style, prepared.root] : [prepared.root]));
  let current = prepared;
  let detach = attachNavigation(current.root, options);
  const dispose = () => {
    if (active.get(container) !== dispose) return;
    detach();
    if (sheet) shadow.adoptedStyleSheets = originalSheets;
    shadow.replaceChildren(container.ownerDocument.createElement('slot'));
    active.delete(container);
  };
  active.set(container, dispose);
  return {
    get root() { return current.root; },
    get trace() { return current.trace; },
    dispose,
    assertActive() {
      if (active.get(container) !== dispose) throw new Error('LeanPrint mount is disposed or superseded');
    },
    replace(next: ReturnType<typeof prepare>) {
      // Preparation, validation and navigation-link resolution already finished.
      // All mounts use the same options, so stylesheet contents are unchanged.
      detach();
      current.root.replaceWith(next.root);
      current = next;
      detach = attachNavigation(current.root, options);
    },
  };
}

/** Whole-document compatibility API. A new call intentionally replaces its panel. */
export function mountLeanPrint(container: HTMLElement, plan: unknown,
  options: MountOptions = {}): MountedPlan {
  const mounted = install(container, prepare(container, checkRenderInput(plan), options), options);
  return {get root() { return mounted.root; }, get trace() { return mounted.trace; }, dispose: mounted.dispose};
}

function validateInput(input: DeclarationMountInput): CheckedPlan {
  if (!input || typeof input.occurrenceId !== 'string' || !input.occurrenceId.length)
    throw new PlanContractError('Declaration mount requires a nonempty host occurrenceId');
  if (!(typeof input.revision === 'string' || typeof input.revision === 'number'
      && Number.isFinite(input.revision)))
    throw new PlanContractError('Declaration mount requires a string or finite numeric revision');
  const checked = checkRenderInput(input.plan);
  const plan = checked.plan;
  if (plan.blocks.length !== 1 || plan.blocks[0].kind !== 'declaration')
    throw new PlanContractError('Declaration mount requires exactly one top-level declaration block');
  return checked;
}

/** Mount one host occurrence. Use one container per occurrence so unrelated
 * edits never reparse, render or replace neighboring declarations. */
export function mountDeclaration(container: HTMLElement, input: DeclarationMountInput,
  options: MountOptions = {}): MountedDeclaration {
  const checked = validateInput(input);
  const occurrenceId = input.occurrenceId;
  let revision = input.revision;
  const context = (next: DeclarationMountInput) => ({hostOccurrenceId: occurrenceId, hostRevision: next.revision});
  const mounted = install(container, prepare(container, checked, options, context(input)), options);
  return {
    occurrenceId,
    get revision() { return revision; },
    get root() { return mounted.root; },
    get trace() { return mounted.trace; },
    dispose: mounted.dispose,
    update(next) {
      mounted.assertActive();
      const checked = validateInput(next);
      if (next.occurrenceId !== occurrenceId)
        throw new PlanContractError('Declaration mount occurrenceId cannot change');
      if (next.revision === revision) return;
      const prepared = prepare(container, checked, options, context(next));
      mounted.replace(prepared);
      revision = next.revision;
    },
  };
}
