/** KaTeX trust is limited to links and metadata generated from typed fragments. */
import type {MathRenderer} from './render.ts';

export interface KaTeXLike {
  renderToString(tex: string, options: Record<string, unknown>): string;
}

/** These inner math environments accept a vertical-position hint in LaTeX.
KaTeX instead prints it as a cell (or rejects the following column argument).
There is no equivalent KaTeX baseline option, so remove only that hint from
the browser projection. The canonical formula remains the native TeX input. */
function compatibleAlignment(tex: string): string {
  return tex.replace(/\\begin\{(aligned|alignedat|gathered|array)\}(\s*)\[\s*[tbc]\s*\]/g,
    (match, environment: string, space: string, offset: number) => {
      // An escaped backslash is text or a row break, not a \begin command.
      let preceding = 0;
      for (let i = offset - 1; i >= 0 && tex[i] === '\\'; --i) preceding++;
      return preceding % 2 === 0 ? `\\begin{${environment}}${space}` : match;
    });
}

export function katexRenderer(katex: KaTeXLike): MathRenderer {
  return (tex, display, macros, allowedReferenceIds, allowStop, allowedHrefs,
      allowedFragmentMarkers) =>
    katex.renderToString(compatibleAlignment(tex), {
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
      // Every call already renders in math mode. Registered glyph assets use
      // LaTeX's ensuremath wrapper so they also work in native text contexts.
      // Retain grouping when projecting that wrapper into KaTeX mathematics.
      strict: 'ignore', maxExpand: 1000, maxSize: 25,
      macros: {'\\ensuremath': '{#1}', ...macros},
    });
}
