import * as vscode from 'vscode';
import * as fs from 'node:fs/promises';
import * as path from 'node:path';
import { createHash } from 'node:crypto';
import assert from 'node:assert/strict';

async function until(predicate: () => boolean, timeout = 120000): Promise<void> {
  const start = Date.now();
  while (!predicate()) { if (Date.now() - start > timeout) throw new Error('Timed out waiting for CKN preview'); await new Promise(r => setTimeout(r, 20)); }
}
export async function run(): Promise<void> {
  const root = process.env.LIVEVERSO_TEST_ROOT!;
  const filename = process.env.LIVEVERSO_CKN_FILE!;
  const requested = process.env.LIVEVERSO_CAPTURE_DECLARATION;
  const shots = path.join(root, 'test-results/ckn'); await fs.mkdir(shots, { recursive: true });
  const configure = async (key: string, value: unknown) => vscode.workspace.getConfiguration().update(key, value, vscode.ConfigurationTarget.Global);
  await configure('lean4.infoview.autoOpen', false);
  await configure('liveverso.backendPath', path.join(root, 'backend/.lake/build/bin/liveverso-parser'));
  await configure('workbench.colorTheme', 'Default Light Modern');
  await configure('editor.minimap.enabled', false);
  await configure('editor.fontSize', 15);
  await configure('editor.wordWrap', 'on');
  await configure('editor.stickyScroll.enabled', false);
  const extension = vscode.extensions.getExtension('liveverso.liveverso')!;
  assert.ok(extension); assert.notEqual(extension.extensionPath, root);
  await configure('liveverso.leanPrintPath', process.env.LIVEVERSO_TEST_BUNDLED_PRINTER === '1'
    ? path.join(extension.extensionPath, 'integrations/leanprint') : '');
  const api = await extension.activate();
  const source = await fs.readFile(filename, 'utf8');
  let doc = await vscode.workspace.openTextDocument(filename);
  let editor = await vscode.window.showTextDocument(doc, { viewColumn: vscode.ViewColumn.One });
  await vscode.commands.executeCommand('workbench.action.closeSidebar');
  await vscode.commands.executeCommand('workbench.action.closeAuxiliaryBar');
  await vscode.commands.executeCommand('workbench.action.closePanel');
  function choose(name: string) {
    let offset = doc.getText().search(new RegExp(`\\b(?:def|structure|theorem) ${name}\\b`));
    if (offset < 0) offset = doc.getText().search(new RegExp(`#render\\s+(?:[A-Za-z_][A-Za-z0-9_]*\\.)*${name}\\b`));
    assert.ok(offset >= 0, name);
    const pos = doc.positionAt(offset);
    editor.selection = new vscode.Selection(pos, pos);
    editor.revealRange(new vscode.Range(Math.max(0, pos.line - (requested ? 0 : 10)), 0, pos.line + 14, 0), vscode.TextEditorRevealType.AtTop);
  }
  choose(requested || 'epsilonRegularityL3');
  const openStarted = performance.now();
  await vscode.commands.executeCommand('liveverso.openPreview');
  await vscode.commands.executeCommand('liveverso.setProfile', 'leantex');
  if (process.env.LIVEVERSO_WHOLE === '1') {
    await vscode.commands.executeCommand('liveverso.setScope', 'document');
    const complete = () => {
      const s = api.previewState();
      const done = s.document.find((m: any) => m.type === 'documentDone');
      return done && s.documentPainted?.generation === done.generation && s.documentPainted.version === doc.version;
    };
    await until(complete);
    const first = api.previewState();
    const openMs = performance.now() - openStarted;
    console.log(`WHOLE DOCUMENT OPEN: ${Math.round(openMs)} ms (including webview paint)`);
    console.log(`WHOLE DOCUMENT HOST: ${Math.round(first.document.find((m: any) => m.type === 'documentDone').elapsedMs)} ms`);
    assert.equal(first.document.find((m: any) => m.type === 'documentDone').errors, 0, JSON.stringify(first.document.filter((m: any) => m.update?.state === 'error').slice(0, 2)));
    const inclusionCount = [...source.matchAll(/^#render\s/gm)].length;
    const sectionCount = first.document.filter((m: any) => m.type === 'documentSemantic').length;
    if (inclusionCount) assert.ok(sectionCount >= inclusionCount, 'Include explicit #render commands alongside locally documented declarations');
    else assert.ok(sectionCount >= 9);
    assert.equal(first.documentPainted.errors, 0);
    const rendered = first.document.filter((m: any) => m.type === 'documentSemantic').map((m: any) => m.update);
    const names = rendered.map((m: any) => m.name);
    if (requested) assert.ok(names[0].endsWith(`.${requested}`), `Current declaration must render first: ${names[0]}`);
    if (!inclusionCount) assert.equal(new Set(names).size, names.length, 'Each checked declaration renders exactly once');
    if (requested === 'IsAdmissibleCoefficient') {
      assert.equal(names.filter((n: string) => n.endsWith('.IsAdmissibleCoefficient')).length, 1);
      assert.ok(first.document.some((m: any) => m.type === 'documentRemove' && m.keys.length >= 4),
        'Field doc comments are contained in their structure');
    }
    choose(requested || 'solitonSum');
    await new Promise(r => setTimeout(r, 200));
    assert.equal(api.previewState().documentPainted.generation, first.documentPainted.generation, 'Cursor movement must not rebuild the document');
    await screenshot('whole-document-kdv');
    const editStarted = performance.now();
    try {
      await editor.edit(edit => edit.insert(new vscode.Position(0, 0), '-- Whole-document unsaved-edit check\n'));
      await until(complete);
      assert.equal(api.previewState().document.find((m: any) => m.type === 'documentDone').errors, 0, JSON.stringify(api.previewState().document.filter((m: any) => m.update?.state === 'error')));
      assert.equal(api.previewState().documentPainted.errors, 0);
      console.log(`WHOLE DOCUMENT WARM EDIT: ${Math.round(performance.now() - editStarted)} ms`);
      await fs.writeFile(path.join(shots, 'whole-performance.json'), JSON.stringify({
        openMs, prefixEditMs: performance.now() - editStarted, sections: sectionCount,
        sourceSha256: createHash('sha256').update(source).digest('hex'),
        errors: api.previewState().documentPainted.errors,
      }, null, 2));
    } finally {
      await editor.edit(edit => edit.replace(new vscode.Range(doc.positionAt(0), doc.positionAt(doc.getText().length)), source));
      await vscode.window.showTextDocument(doc, { viewColumn: vscode.ViewColumn.One });
      await vscode.commands.executeCommand('workbench.action.files.revert');
    }
    await until(complete);
    assert.equal(await fs.readFile(filename, 'utf8'), source);
    await vscode.commands.executeCommand('liveverso.setScope', 'declaration');
    console.log('WHOLE DOCUMENT PASSED: all declarations typeset once; cursor changes retain the rendered document');
    await vscode.commands.executeCommand('workbench.action.closeAllEditors');
    return;
  }
  const ready = (name: string) => {
    const s = api.previewState();
    if (s.semantic?.state === 'error') throw new Error(s.semantic.message);
    return s.semantic?.name?.endsWith('.' + name) && s.semanticPainted?.key === s.semantic.key && s.semanticPainted?.state === 'checked' && s.semanticPainted?.version === doc.version;
  };
  await until(() => ready(requested || 'epsilonRegularityL3'));
  console.log(`FIRST PREVIEW: ${Math.round(performance.now() - openStarted)} ms (including webview paint)`);
  assert.equal(api.previewState().semanticPainted.errors, 0);
  if (requested) {
    const workerStarts = api.previewState().semanticWorkerStarts;
    await vscode.commands.executeCommand('workbench.action.closeAllEditors');
    doc = await vscode.workspace.openTextDocument(filename);
    editor = await vscode.window.showTextDocument(doc, { viewColumn: vscode.ViewColumn.One });
    choose(requested);
    const reopenStarted = performance.now();
    await vscode.commands.executeCommand('liveverso.openPreview');
    await until(() => ready(requested));
    assert.equal(api.previewState().semanticWorkerStarts, workerStarts, 'Closing and reopening must reuse the Lean worker');
    console.log(`WARM REOPEN: ${Math.round(performance.now() - reopenStarted)} ms (same worker)`);
    await vscode.commands.executeCommand('liveverso.renderCorrectly');
    await until(() => ready(requested));
    assert.match(api.previewState().semantic.message, /Full file checked/);
    assert.equal(api.previewState().semanticPainted.errors, 0);
    await screenshot(`ckn-${requested}-leantex`);
    if (process.env.LIVEVERSO_TEST_NAVIGATION === '1') {
      const details = JSON.parse(await fs.readFile(path.join(shots, 'navigation.json'), 'utf8'));
      await until(() => vscode.window.activeTextEditor?.document.uri.toString() === details.uri
        && vscode.window.activeTextEditor?.selection.active.line === details.range.start.line);
      assert.ok(vscode.window.activeTextEditor!.document.lineAt(details.range.start.line).text.includes('MemLp'));
      console.log('NAVIGATION PASSED: hover signature/documentation and click to exact Mathlib declaration');
    }

    assert.equal(await fs.readFile(filename, 'utf8'), source, 'Screenshot must match the current file on disk');
    console.log(`CAPTURE PASSED: ${requested}, ${api.previewState().semanticPainted.math} formulas, zero errors, full file checked`);
    await vscode.commands.executeCommand('workbench.action.closeAllEditors');
    return;
  }
  assert.ok(api.previewState().semanticPainted.math >= 10);
  await editor.edit(edit => edit.insert(doc.positionAt(doc.getText().length), '\n#eval IO.sleep 10000\n'));
  await until(() => ready('epsilonRegularityL3'));
  const start = performance.now();
  const word = doc.getText().indexOf('quantitative Hölder');
  await editor.edit(edit => edit.insert(doc.positionAt(word), 'uniform, '));
  await until(() => api.previewState().painted?.version === doc.version, 2000);
  const proseMs = performance.now() - start;
  assert.ok(proseMs < 1000, `Prose blocked for ${proseMs} ms`);
  await until(() => ready('epsilonRegularityL3'), 6000);
  const semanticMs = performance.now() - start;
  assert.equal(await fs.readFile(filename, 'utf8'), source, 'Must not save source edits');
  await editor.edit(edit => edit.replace(new vscode.Range(doc.positionAt(0), doc.positionAt(doc.getText().length)), source));
  await vscode.window.showTextDocument(doc, { viewColumn: vscode.ViewColumn.One });
  await vscode.commands.executeCommand('workbench.action.files.revert');
  choose('epsilonRegularityL3'); await until(() => ready('epsilonRegularityL3'));

  async function screenshot(stage: string) {
    await fs.writeFile(path.join(shots, 'ready.json'), JSON.stringify({ stage, state: api.previewState(), sourceSha256: createHash('sha256').update(source).digest('hex') }));
    await until(() => require('node:fs').existsSync(path.join(shots, `${stage}.done`)), 60000);
  }
  await screenshot('ckn-theorem-a-leantex');
  choose('caffarelliKohnNirenberg'); await until(() => ready('caffarelliKohnNirenberg'));
  await vscode.commands.executeCommand('liveverso.renderCorrectly');
  assert.match(api.previewState().semantic.message, /Full file checked/);
  await until(() => ready('caffarelliKohnNirenberg'));
  await screenshot('ckn-theorem-c-leantex');
  await vscode.commands.executeCommand('liveverso.setProfile', 'verso');
  await until(() => api.previewState().profilePainted?.profile === 'verso');
  await screenshot('ckn-theorem-c-verso');
  await vscode.commands.executeCommand('liveverso.setProfile', 'leantex');
  await until(() => api.previewState().profilePainted?.profile === 'leantex');
  const switchMs = api.previewState().profilePainted.elapsedMs;
  assert.ok(switchMs < 16, `Warm profile switch took ${switchMs}ms`);
  await fs.writeFile(path.join(shots, 'validation.json'), JSON.stringify({ sourceSha256: createHash('sha256').update(source).digest('hex'), proseMs, semanticMs, switchMs, math: api.previewState().semanticPainted.math, errors: api.previewState().semanticPainted.errors, fullFileChecked: true }, null, 2));
  assert.equal(await fs.readFile(filename, 'utf8'), source, 'Screenshot must match the current file on disk');
  console.log(`CKN TEST PASSED: prose ${proseMs.toFixed(1)} ms, semantic ${semanticMs.toFixed(1)} ms, switch ${switchMs.toFixed(1)} ms`);
  await vscode.commands.executeCommand('workbench.action.closeAllEditors');
}
