import * as vscode from 'vscode';
import * as path from 'node:path';
import * as fs from 'node:fs/promises';
import assert from 'node:assert/strict';
async function until(predicate: () => boolean, timeout = 20000): Promise<void> {
  const start = Date.now();
  while (!predicate()) { if (Date.now() - start > timeout) throw new Error('Timed out waiting for preview'); await new Promise(r => setTimeout(r, 20)); }
}
export async function run(): Promise<void> {
  const extension = vscode.extensions.getExtension('liveverso.liveverso')!;
  assert.ok(extension, 'LiveVerso must be installed in the extension host');
  const api = await extension.activate();
  const root = process.env.LIVEVERSO_TEST_ROOT ?? extension.extensionPath;
  if (process.env.LIVEVERSO_TEST_INSTALLED) await vscode.workspace.getConfiguration('liveverso').update('backendPath', path.join(root, 'backend/.lake/build/bin/liveverso-parser'), vscode.ConfigurationTarget.Global);
  if (process.env.LIVEVERSO_TEST_INSTALLED) assert.notEqual(extension.extensionPath, root, 'must test the installed VSIX, not development sources');
  const filename = path.join(root, 'examples/Core.lean');
  const onDisk = await fs.readFile(filename, 'utf8');
  const doc = await vscode.workspace.openTextDocument(filename);
  const editor = await vscode.window.showTextDocument(doc);
  editor.selection = new vscode.Selection(5, 0, 5, 0);
  await vscode.commands.executeCommand('liveverso.openPreview');
  await until(() => api.previewState().painted?.version === doc.version);
  assert.match(api.previewState().update.blocks.map((b: any) => b.html).join(''), /Core documentation/);
  // Lean now has a ten-second command to process. The preview must not wait.
  await editor.edit(edit => edit.insert(doc.positionAt(doc.getText().length), '\n#eval IO.sleep 10000\n'));
  await until(() => api.previewState().painted?.version === doc.version);
  const start = performance.now();
  await editor.edit(edit => edit.replace(new vscode.Range(5, 2, 5, 6), 'CHANGED'));
  await until(() => api.previewState().painted?.version === doc.version, 2000);
  const latency = performance.now() - start;
  assert.ok(latency < 1000, `Prose update waited ${latency}ms`);
  assert.match(api.previewState().update.blocks.map((b: any) => b.html).join(''), /CHANGED/);
  assert.equal(await fs.readFile(filename, 'utf8'), onDisk, 'preview must consume unsaved edits');
  await editor.edit(edit => edit.replace(new vscode.Range(doc.positionAt(0), doc.positionAt(doc.getText().length)), onDisk));
  editor.selection = new vscode.Selection(5, 0, 5, 0);
  await vscode.commands.executeCommand('liveverso.renderCorrectly');
  await until(() => api.previewState().nativeReady !== undefined, 120000);
  assert.ok(api.previewState().nativeReady.math > 0, 'native page must execute bundled KaTeX');
  assert.ok(api.previewState().nativeReady.highlights > 0, 'native page must preserve checked Lean highlights');
  await fs.mkdir(path.join(root, 'test-results'), { recursive: true });
  await fs.writeFile(path.join(root, process.env.LIVEVERSO_TEST_INSTALLED ? 'test-results/installed-extension-host.json' : 'test-results/extension-host.json'), JSON.stringify({ proseEditWhileLeanBusyMs: latency, native: api.previewState().nativeReady }, null, 2));
  console.log(`EXTENSION TESTS PASSED: unsaved prose while Lean is busy: ${latency.toFixed(1)} ms; native math and highlights verified`);
  await vscode.commands.executeCommand('workbench.action.closeAllEditors');
}
