import { test } from 'node:test';
import assert from 'node:assert/strict';
import { markdown } from '../src/preview';

test('PDF-style explicit math in descriptions preserves TeX and literal code', () => {
  const source = String.raw`Bounds $\lambda I\preceq A(x)$ hold. Write ` + '`$x$`' + String.raw` or \$5.

$$\begin{aligned}x &= 1 \\
 y &= 2 % keep newline
\end{aligned}$$`;
  const html = markdown(source).blocks.map(b => b.html).join('');
  assert.ok(html.includes('<code class="math">\\lambda I\\preceq A(x)</code>'));
  assert.ok(html.includes('<code>$x$</code>'));
  assert.ok(html.includes('$5'));
  assert.ok(html.includes('<code class="math display">\\begin{aligned}'));
  assert.ok(html.includes('% keep newline\n'));
  assert.ok(!markdown('An unmatched $ sign.').blocks[0].html.includes('class="math"'));
  assert.ok(!markdown('```lean\n"$x$"\n```').blocks[0].html.includes('class="math"'));
});
