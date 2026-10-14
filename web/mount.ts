/** Opt-in browser mount for a host-owned LeanPrint plan instance.
 * The host supplies targets and actions. The mathematical renderer stays the
 * same pure projection used by standalone HTML.
 */
import katex from 'katex';
import {renderPlan} from './render.ts';
import {katexRenderer} from './katex.ts';
import {attachNavigation, type NavigationBindings} from './navigation.ts';
export {declarationsOf} from './plan.ts';

declare const __LEANPRINT_KATEX_CSS__: string;

export interface MountOptions extends NavigationBindings {
  css?: string;
  /** The standalone title is redundant in a declaration panel. */
  showDocumentTitle?: boolean;
}
export interface MountedPlan {
  root: HTMLElement;
  trace: ReturnType<typeof renderPlan>['trace'];
  dispose(): void;
}

const active = new WeakMap<HTMLElement, () => void>();
const sharedSheets = new Map<string, CSSStyleSheet>();

function sharedSheet(css: string): CSSStyleSheet | null {
  if (typeof CSSStyleSheet === 'undefined') return null;
  const cached = sharedSheets.get(css);
  if (cached) return cached;
  try {
    const sheet = new CSSStyleSheet();
    sheet.replaceSync(css);
    sharedSheets.set(css, sheet);
    return sheet;
  } catch { return null; }
}

export function mountLeanPrint(container: HTMLElement, plan: unknown,
  options: MountOptions = {}): MountedPlan {
  const css = options.css ?? (typeof __LEANPRINT_KATEX_CSS__ === 'string' ? __LEANPRINT_KATEX_CSS__ : '');
  const result = renderPlan(plan, {css, interactiveReferences: true,
    resolveLink: options.resolveLink, renderMath: katexRenderer(katex)});
  const parsed = new DOMParser().parseFromString(result.html, 'text/html');
  const main = parsed.querySelector('main.leanprint-document');
  if (!main) throw new Error('LeanPrint renderer did not return a document root');
  if (!options.showDocumentTitle && main.firstElementChild?.tagName === 'H1')
    main.firstElementChild.remove();
  const cssText = [...parsed.querySelectorAll('head style')].map(node => node.textContent ?? '').join('\n');
  const imported = document.importNode(main, true) as HTMLElement;
  active.get(container)?.();
  const shadow = container.shadowRoot ?? container.attachShadow({mode: 'open'});
  const originalSheets = 'adoptedStyleSheets' in shadow ? [...shadow.adoptedStyleSheets] : [];
  const sheet = 'adoptedStyleSheets' in shadow ? sharedSheet(cssText) : null;
  if (sheet) {
    shadow.adoptedStyleSheets = [...originalSheets, sheet];
    shadow.replaceChildren(imported);
  } else {
    const style = document.createElement('style');
    style.textContent = cssText;
    shadow.replaceChildren(style, imported);
  }
  const detach = attachNavigation(imported, options);
  const dispose = () => {
    if (active.get(container) !== dispose) return;
    detach();
    if (sheet) shadow.adoptedStyleSheets = originalSheets;
    shadow.replaceChildren(document.createElement('slot'));
    active.delete(container);
  };
  active.set(container, dispose);
  return {root: imported, trace: result.trace, dispose};
}
