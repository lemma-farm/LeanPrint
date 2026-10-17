/** Keep mathematical sentences in normal inline flow. Only standalone formula
 * blocks own overflow; nested logical and reference wrappers are not viewports. */
export const READING_FLOW_CSS = `
.logic-binders,.logic-body,.equation-parts,.math-with-fragments{overflow:visible}
.math-with-fragments{vertical-align:baseline}
.logic-scope.compact-body{display:block}
.logic-scope.compact-body>.logic-binders,
.logic-scope.compact-body>.logic-body,
.logic-scope.compact-body>.logic-body>.formula,
.logic-scope.compact-body>.logic-body>.formula>.math-with-fragments{display:inline;overflow:visible}
.logic-scope.compact-body>.logic-body{padding-left:0}
.logic-scope.compact-body>.logic-body::before{content:" "}
.logic-scope.compact-body>.logic-body>.formula .katex-display,
.logic-scope.compact-body>.logic-body>.formula .katex-display>.katex{display:inline;margin:0;white-space:normal}
.logic-scope.compact-body>.logic-body>.formula .katex-html{display:inline;white-space:normal}
`;

/** KaTeX's empty vertical-list rows can overlap a rendered subscript. They
 * position glyphs but must not intercept pointer hits intended for those glyphs. */
export const REFERENCE_HIT_CSS = `
.katex-html .vlist{pointer-events:none}
.katex-html .vlist>span>:not(.pstrut){pointer-events:auto}
`;
