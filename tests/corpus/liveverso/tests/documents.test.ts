import { test } from 'node:test';
import assert from 'node:assert/strict';
import { regions, selectRegion, normalizeBody, exactSource, lineAt, SourceLines, containedDeclarationDocs } from '../src/documents';

test('Lean container lexer ignores comments and string literals, supports nested comments and Unicode', () => {
  const text = 'def fake := " /-! fake -/"\ndef raw := r##" /-- fake -/ "##\n/- outer /-! nested -/ -/\n-- /-! fake -/\nset_option doc.verso true\n/-! α😀\n*bold* -/\n/-- docs /- nested -/ tail -/\ndef x := 1';
  const docs = regions(text);
  assert.equal(docs.length, 2); assert.equal(docs[0].syntax, 'verso');
  assert.match(docs[0].source, /α😀/); assert.match(docs[1].source, /nested/);
  assert.equal(selectRegion(docs, text.length), docs[1]);
  assert.equal(lineAt(text, docs[0].bodyStart), 5);
});
test('auto syntax mode respects module overrides and namespace scope', () => {
  const docs = regions('set_option doc.verso true\nnamespace A\nset_option doc.verso false\n/-! legacy -/\nend A\n/-- verso -/\nset_option doc.verso.module false\n/-! legacy module -/');
  assert.deepEqual(docs.map(d => d.syntax), ['markdown', 'verso', 'markdown']);
  assert.equal(regions('/-! x -/', 'verso')[0].syntax, 'verso');
});
test('manuals consume the rest of the file, including Lean doc comments in examples', () => {
  const text = 'import VersoManual\n#doc (Manual) "Test" =>\nA paragraph\n```lean\n/-- Inside a fence -/\ndef x := 1\n```';
  const docs = regions(text); assert.equal(docs.length, 1); assert.equal(docs[0].kind, 'manual');
  const full = exactSource(text, '/tmp/output', docs[0]);
  assert.match(full, /#docs \(Manual\) _liveVersoDocument "Test"/);
  assert.match(full, /#liveverso_render "\/tmp\/output" _liveVersoDocument/);
  assert.match(full, /Inside a fence/);
});
test('normalization preserves line numbers and nested indentation', () => {
  assert.equal(normalizeBody('\n  # Header\r\n\n  * one\n    continuation\n'), '\n# Header\n\n* one\n  continuation\n');
});
test('incomplete doc comments remain previewable', () => {
  const d = regions('set_option doc.verso true\n/-! unfinished')[0]; assert.equal(d.source, ' unfinished');
});
test('full render import preserves Lean module header and escaped output filenames', () => {
  const src = '/- Copyright /- nested -/ -/\nmodule\npublic import Lean\n';
  const full = exactSource(src, '/tmp/a"b');
  assert.match(full, /module\n\nimport LiveVerso.Exact\npublic import/);
  assert.match(full, /a\\"b/); assert.equal(src.includes('LiveVerso.Exact'), false);
});

test('checked declaration ranges own field docs, not adjacent declarations or module prose', async () => {
  const { containedDeclarationDocs } = await import('../src/documents');
  const text = '/-- Record. -/\nstructure S where\n  /-- First. -/\n  a : Nat\n  /-- Second. -/\n  b : Nat\n/-! Next section -/\n/-- Next. -/\ndef next := 1';
  const docs = regions(text);
  assert.deepEqual(containedDeclarationDocs(docs, text, 1, 5).map(d => d.source.trim()), ['First.', 'Second.']);
  assert.equal(docs.length, 5, 'the lexer still exposes individual docs for cursor/Verso views');
});

test('indexed source positions preserve LSP UTF-16 columns and line boundaries', () => {
  for (const text of ['', '\n', 'α😀\r\nβ\nend', 'one\n\nthree\n']) {
    const lines = new SourceLines(text);
    for (let offset = 0; offset <= text.length; offset++) {
      assert.deepEqual(lines.positionAt(offset), {line: lineAt(text, offset),
        character: offset - (offset ? text.lastIndexOf('\n', offset - 1) : -1) - 1});
    }
  }
});

test('indexed ownership matches literal source ranges, including multiline docs and changed snapshots', () => {
  const source = '/-! Intro -/\r\n/-- 😀 Record.\nMore. -/\nstructure S where\n  /-- A. -/\n  a : Nat\n  /-- B.\nMore. -/\n  b : Nat\n/-- Next. -/\ndef next := 1\n/-- unfinished';
  const docs = regions(source);
  // The same array with different source contents must not reuse stale positions.
  for (const text of [source, source.replace('😀', '\n\n'), source]) {
    for (let start = 0; start < 14; start++) for (let end = start; end < 14; end++) {
      const expected = docs.filter(d => d.kind === 'declaration' && lineAt(text, d.start) >= start
        && lineAt(text, d.end - 1) <= end);
      assert.deepEqual(containedDeclarationDocs(docs, text, start, end), expected);
    }
  }
});
