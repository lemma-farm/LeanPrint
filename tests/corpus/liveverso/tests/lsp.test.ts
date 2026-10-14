import {test} from 'node:test';
import assert from 'node:assert/strict';
import * as fs from 'node:fs/promises';
import * as os from 'node:os';
import * as path from 'node:path';
import {LeanTransport} from '../src/lsp';

test('superseded RPC cancels promptly without blocking a newer request', async () => {
  const dir = await fs.mkdtemp(path.join(os.tmpdir(), 'liveverso-rpc-test-'));
  let transport: LeanTransport | undefined;
  try {
    const server = path.join(dir, 'server');
    await fs.writeFile(server, `#!/usr/bin/env node
let buffer = Buffer.alloc(0), cancelled = [];
function send(result, id) {const b=Buffer.from(JSON.stringify({jsonrpc:'2.0',id,result})); process.stdout.write('Content-Length: '+b.length+'\\r\\n\\r\\n'); process.stdout.write(b);}
process.stdin.on('data', chunk => {buffer=Buffer.concat([buffer,chunk]); while(true) {const h=buffer.indexOf('\\r\\n\\r\\n'); if(h<0)return; const n=Number(/Content-Length: (\\d+)/.exec(buffer.subarray(0,h).toString())[1]); if(buffer.length<h+4+n)return; const m=JSON.parse(buffer.subarray(h+4,h+4+n)); buffer=buffer.subarray(h+4+n); if(m.method==='$/cancelRequest')cancelled.push(m.params.id); else if(m.method==='slow')setTimeout(()=>send('obsolete',m.id),1000); else send(cancelled,m.id); }});
`);
    await fs.chmod(server, 0o755);
    transport = new LeanTransport(server, dir, process.env, () => {});
    const controller = new AbortController();
    const slow = transport.request('slow', {}, 3000, controller.signal);
    const rejected = assert.rejects(slow, /Superseded/);
    controller.abort();
    await rejected;
    const ids = await transport.request('fast', {}, 500);
    assert.equal(ids.length, 1);
    await assert.rejects(transport.request('never sent', {}, 500, controller.signal), /Superseded/);
  } finally {transport?.dispose(); await fs.rm(dir, {recursive:true, force:true});}
});
