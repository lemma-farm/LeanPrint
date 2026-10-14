/** KaTeX trust is limited to links and metadata generated from typed fragments. */
import type {MathRenderer} from './render.ts';

export interface KaTeXLike {
  renderToString(tex: string, options: Record<string, unknown>): string;
}

export function katexRenderer(katex: KaTeXLike): MathRenderer {
  return (tex, display, macros, allowedReferenceIds, allowStop, allowedHrefs,
      allowedFragmentMarkers) =>
    katex.renderToString(tex, {
      displayMode: display, throwOnError: true,
      trust: (context: any) => (
        (context.command === '\\htmlData'
          && ((Object.keys(context.attributes ?? {}).length === 2
            && allowedReferenceIds?.has(context.attributes?.['data-lean-ref']) === true
            && allowedFragmentMarkers?.get(context.attributes?.['data-lean-frag'])
              === context.attributes?.['data-lean-ref'])
            || (Object.keys(context.attributes ?? {}).length === 1
              && allowStop === true && context.attributes?.['data-lean-stop'] === '1')))
        || (context.command === '\\href' && allowedHrefs?.has(context.url) === true)),
      strict: 'ignore', maxExpand: 1000, maxSize: 25, macros,
    });
}
