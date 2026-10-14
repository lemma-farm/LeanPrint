/* Read the same plan.json as probe.py; render static, offline KaTeX HTML. */
const fs = require('node:fs');
const path = require('node:path');
const katex = require('katex');

const out = process.argv[2];
if (!out) throw new Error('usage: node probe.cjs OUTPUT_DIRECTORY');
const plan = JSON.parse(fs.readFileSync(path.join(out, 'plan.json'), 'utf8'));
const escape = s => String(s).replace(/[&<>"']/g, c => ({
  '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;',
})[c]);
let count = 0;
const math = (value, display = false) => {
  const source = typeof value === 'string' ? value : value.tex;
  if (typeof source !== 'string') throw new Error('missing exact printed leaf');
  count++;
  return katex.renderToString(source, {
    displayMode: display, throwOnError: true, trust: false,
    strict: 'ignore', maxExpand: 1000, maxSize: 25,
    macros: {...plan.assets.htmlMacros, '\\LeanCode': '\\texttt{#1}'},
  });
};
const render = node => {
  switch (node.kind) {
    case 'formula':
      return `<div class="formula">${math(node.expr, true)}</div>`;
    case 'scope': {
      const values = node.bindings.map(b => math(node.assumptions ? b.type : b.bindingTex));
      return `<section class="logic-scope"><p class="logic-binders"><strong>${escape(node.label)}</strong> ${values.join(', ')}</p><div class="logic-body">${render(node.body)}</div></section>`;
    }
    case 'group':
      return `<section class="logic-group" data-role="${escape(node.role)}"><div class="logic-label">${escape(node.label)}</div><ol class="logic-branches">${node.children.map(c => `<li class="logic-branch">${render(c)}</li>`).join('')}</ol></section>`;
    case 'let':
      return `<p class="logic-binders"><strong>Let</strong> ${node.bindings.filter(b => !b.isProp).map(b => math(`${b.nameTex.tex ?? b.nameTex} := ${b.value.tex ?? b.value}`)).join(', ')}</p>${render(node.body)}`;
    default:
      throw new Error(`unsupported logical node ${node.kind}`);
  }
};
const cssPath = process.env.KATEX_CSS;
if (!cssPath) throw new Error('KATEX_CSS must point to an installed KaTeX stylesheet');
const css = fs.readFileSync(cssPath, 'utf8').replace(/url\((?:['"]?)(fonts\/[^)'" ]+)(?:['"]?)\)/g, (_all, relative) => {
  const bytes = fs.readFileSync(path.join(path.dirname(cssPath), relative));
  const mime = relative.endsWith('.woff2') ? 'font/woff2' : relative.endsWith('.woff') ? 'font/woff' : 'font/ttf';
  return `url(data:${mime};base64,${bytes.toString('base64')})`;
});
const d = plan.declaration;
const html = `<!doctype html><html lang="en"><head><meta charset="utf-8"><title>${escape(d.title)}</title><style>${css}</style><style>
body{font:16px/1.5 system-ui,sans-serif;max-width:70rem;margin:2rem auto;padding:0 2rem;color:#24313b}
.logic-scope{border-left:2px solid #cad6da;padding-left:1rem;margin:1rem 0}.logic-body{padding-left:.5rem}
.logic-group{margin:1rem 0}.logic-label{font-weight:600}.logic-branches{padding-left:1.5rem}
.logic-branch{margin:.6rem 0}.formula{overflow-x:auto}.katex-display{text-align:left!important}
</style></head><body><main class="leanprint-declaration" data-declaration-id="${escape(d.id)}"><h1>${escape(d.title)}</h1>${render(d.body)}</main></body></html>`;
fs.writeFileSync(path.join(out, 'probe.html'), html);
console.log(JSON.stringify({formulaCount: count, branches: (html.match(/class="logic-branch"/g) || []).length}));
