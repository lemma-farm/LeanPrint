/** Keep mathematical sentences in normal inline flow. A scope contains atoms
 * that cannot wrap; inline logical and reference wrappers remain transparent. */
export const READING_FLOW_CSS = `
.logic-binders,.logic-body,.equation-parts,.math-with-fragments{overflow:visible}
.logic-scope,.logic-assumption{overflow-x:auto}
/* Joined quantifier headers share a line; later nested clauses retain their boundary. */
.logic-scope .logic-scope,.logic-scope .logic-assumption,
.logic-assumption .logic-scope,.logic-assumption .logic-assumption{border-left:1px solid #d6d6dc;padding-left:.55rem}
.logic-scope.joined-scope>.logic-body>.logic-scope>.logic-body>.logic-group{flex-basis:100%}
.logic-scope.joined-scope>.logic-body>.logic-scope>.logic-body>.logic-scope{flex-basis:100%}
:is(.logic-binders,.declaration-signature) .katex-base.leanprint-wrap{display:inline;white-space:normal}
:is(.logic-binders,.declaration-signature) :is(.katex,.katex-html){white-space:normal}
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
