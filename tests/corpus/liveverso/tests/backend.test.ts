import { test } from 'node:test';
import assert from 'node:assert/strict';
import * as path from 'node:path';
import { ParserBackend } from '../src/backend';
const executable = path.resolve('backend/.lake/build/bin/liveverso-parser');

test('upstream parser and renderer preserve Verso semantics, math, lists and references', async () => {
  const b = new ParserBackend(executable);
  try {
    const result = await b.parse('# Title\n\n*Bold*, _italic_, $`x^2`, $$`x+y`, and [link][ref].\n\n* one\n* two\n\n[ref]: https://example.org/\n');
    const html = result.blocks.map(b => b.html).join('');
    assert.equal(result.errors.length, 0); assert.match(html, /<strong>Bold<\/strong>/);
    assert.match(html, /<em>italic<\/em>/); assert.match(html, /class="math display"/);
    assert.match(html, /<ul><li>/); assert.match(html, /href="https:\/\/example.org\/"/);
  } finally { b.dispose(); }
});
test('semantic code is never executed on the fast path and pending status is explicit', async () => {
  const b = new ParserBackend(executable);
  try {
    const result = await b.parse('Before.\n\n```lean\n#eval IO.sleep 10000\n```\n\nAfter.');
    assert.ok(result.elapsedMs < 200); assert.ok(result.blocks.some(b => b.pending.includes('Code block: lean')));
    assert.match(result.blocks.at(-1)!.html, /After/);
  } finally { b.dispose(); }
});
test('unfinished roles recover locally and preserve later paragraphs', async () => {
  const b = new ParserBackend(executable);
  try {
    const result = await b.parse('Good paragraph.\n\nAn unfinished {lean\n\nLast paragraph.\n');
    assert.ok(result.errors.length > 0); assert.match(result.blocks[0].html, /Good paragraph/);
    assert.ok(result.blocks.some(b => b.html.includes('Last paragraph')));
  } finally { b.dispose(); }
});
test('footnotes, definition lists, images and UTF-8 spans use the upstream grammar', async () => {
  const b = new ParserBackend(executable);
  try {
    const source = 'α😀 has a note[^n].\n\n[^n]: An _explanation_.\n\n: A term\n  Its definition.\n\n![alt](x.png)\n';
    const result = await b.parse(source), html = result.blocks.map(b => b.html).join('');
    assert.equal(result.errors.length, 0); assert.match(html, /<details class="footnote">/);
    assert.match(html, /<dl>/); assert.match(html, /<img src="x.png" alt="alt"/);
    for (const block of result.blocks) assert.ok(Buffer.from(source).subarray(block.start, block.end).length > 0);
  } finally { b.dispose(); }
});
