/** Optional interactive reference adapter for HTML rendered from a plan. */
export interface NavigationTarget {
  id: string;
  declaration: string | null;
  bindingId?: string | null;
  occurrence?: number | null;
}
export type NavigationAction = 'hover' | 'focus' | 'click';
export interface NavigationContext {
  /** Stable container occurrence supplied by the host, independent of the plan. */
  hostOccurrenceId?: string;
  hostRevision?: string | number;
  declarationId?: string | null;
  occurrenceKey?: string | null;
  formulaPath?: string | null;
  formulaNodeKey?: string | null;
  source?: unknown;
}
/** Resolved semantic references under the pointer, innermost first. Hosts may
 * preview an enclosing definition when the leaf is a bound argument. Activation
 * still targets the exact innermost occurrence. DOM anchors are never serialized. */
export interface NavigationPreviewContext extends NavigationContext {
  action: 'hover' | 'focus';
  references: ReadonlyArray<{target: NavigationTarget; element: Element}>;
}
export interface NavigationBindings {
  resolveLink?: (target: NavigationTarget, context: NavigationContext) => string | null | undefined;
  onActivate?: (target: NavigationTarget, context: NavigationContext) => void;
  onPreview?: (target: NavigationTarget, context: NavigationPreviewContext) => void;
}

function findTarget(fragments: unknown, id: string, ordinal?: number): NavigationTarget | undefined {
  if (!Array.isArray(fragments)) return;
  let cursor = 0;
  const matches: NavigationTarget[] = [];
  const visit = (items: any[]): void => {
    for (const fragment of items) {
      if (!fragment || typeof fragment !== 'object') continue;
      if (fragment.kind === 'reference') {
        const position = cursor++;
        const target = fragment.target;
        if (target?.id === id && (ordinal === undefined || ordinal === position)
            && typeof target.id === 'string' && /^[0-9_]+$/.test(target.id)
            && (target.declaration === null || typeof target.declaration === 'string')
            && (target.bindingId == null || typeof target.bindingId === 'string')
            && (target.occurrence == null || (Number.isSafeInteger(target.occurrence)
              && target.occurrence >= 0)))
          matches.push({id: target.id, declaration: target.declaration,
            bindingId: target.bindingId ?? null, occurrence: target.occurrence ?? null});
        if (Array.isArray(fragment.children)) visit(fragment.children);
      } else if (fragment.kind === 'group' && Array.isArray(fragment.children))
        visit(fragment.children);
    }
  };
  visit(fragments);
  // Old single-attribute markers are accepted only if the semantic ID occurs
  // once; an ambiguous legacy marker must never route to an arbitrary target.
  return matches.length === 1 ? matches[0] : undefined;
}

function targetAt(marker: Element, root: Element): {target: NavigationTarget; context: NavigationContext} | undefined {
  const id = marker.getAttribute('data-lean-ref');
  if (!id || !/^[0-9_]+$/.test(id)) return;
  const fragmentIndex = marker.getAttribute('data-lean-frag');
  if (fragmentIndex !== null && !/^(0|[1-9][0-9]*)$/.test(fragmentIndex)) return;
  const ordinal = fragmentIndex === null ? undefined : Number(fragmentIndex);
  if (ordinal !== undefined && !Number.isSafeInteger(ordinal)) return;
  const owner = marker.closest('[data-math-fragments]');
  if (!owner || !root.contains(owner)) return;
  try {
    const target = findTarget(JSON.parse(owner.getAttribute('data-math-fragments') ?? ''), id, ordinal);
    if (!target) return;
    const context = JSON.parse(owner.getAttribute('data-math-context') || '{}');
    if (!context || typeof context !== 'object' || Array.isArray(context)) return;
    return {target, context};
  } catch { return; }
}

/** Per-container navigation: no global resolver or application action is assumed. */
export function attachNavigation(
  root: Element,
  bindings: NavigationBindings | ((target: NavigationTarget, action: NavigationAction) => void) = {},
): () => void {
  const handlesActions = typeof bindings === 'function' || Boolean(bindings.onPreview || bindings.onActivate);
  const canActivate = typeof bindings === 'function' || Boolean(bindings.onActivate);
  const restoredTabindex = new Map<Element, string | null>();
  const restoredRole = new Map<Element, string | null>();
  if (handlesActions) {
    for (const marker of root.querySelectorAll('[data-lean-ref]')) {
      if (!marker.closest('a') && !marker.hasAttribute('tabindex')) {
        restoredTabindex.set(marker, null);
        marker.setAttribute('tabindex', '0');
      }
      if (canActivate && !marker.closest('a') && !marker.hasAttribute('role')) {
        restoredRole.set(marker, null);
        marker.setAttribute('role', 'button');
      }
    }
  }
  const handle = (event: Event): void => {
    const eventTarget = event.target;
    const HostElement = root.ownerDocument.defaultView?.Element;
    if (!HostElement || !(eventTarget instanceof HostElement)) return;
    const marker = eventTarget.closest('[data-lean-ref]');
    if (!marker || !root.contains(marker)) return;
    if (event.type === 'keydown') {
      const key = (event as KeyboardEvent).key;
      if (!canActivate || (key !== 'Enter' && key !== ' ') || marker.closest('a')) return;
      event.preventDefault();
    }
    const stop = eventTarget.closest('[data-lean-stop]');
    if (stop && marker.contains(stop)) return;
    const found = targetAt(marker, root);
    if (!found) return;
    const {target, context} = found;
    if (typeof bindings === 'function') {
      bindings(target, event.type === 'click' || event.type === 'keydown' ? 'click'
        : event.type === 'focusin' ? 'focus' : 'hover');
      return;
    }
    if (event.type === 'click' || event.type === 'keydown') {
      if (bindings.onActivate) {
        event.preventDefault();
        bindings.onActivate(target, context);
      }
    } else if (bindings.onPreview) {
      const references = [{target, element: marker}];
      for (let parent = marker.parentElement?.closest('[data-lean-ref]');
          parent && root.contains(parent); parent = parent.parentElement?.closest('[data-lean-ref]')) {
        const enclosing = targetAt(parent, root);
        if (enclosing) references.push({target: enclosing.target, element: parent});
      }
      bindings.onPreview(target, {...context,
        action: event.type === 'focusin' ? 'focus' : 'hover', references});
    }
  };
  root.addEventListener('pointerover', handle);
  root.addEventListener('focusin', handle);
  root.addEventListener('click', handle);
  root.addEventListener('keydown', handle);
  return () => {
    root.removeEventListener('pointerover', handle);
    root.removeEventListener('focusin', handle);
    root.removeEventListener('click', handle);
    root.removeEventListener('keydown', handle);
    for (const [marker, previous] of restoredTabindex) {
      if (previous === null) marker.removeAttribute('tabindex');
      else marker.setAttribute('tabindex', previous);
    }
    for (const [marker, previous] of restoredRole) {
      if (previous === null) marker.removeAttribute('role');
      else marker.setAttribute('role', previous);
    }
  };
}
