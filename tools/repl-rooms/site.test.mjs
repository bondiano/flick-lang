import assert from 'node:assert/strict';
import { once } from 'node:events';
import { mkdir, mkdtemp, rm, symlink, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import test from 'node:test';
import { createRoomServer } from './server.mjs';

test('site mode serves only regular published files under /flick-lang/ alongside the API', async t => {
  const temp = await mkdtemp(join(tmpdir(), 'flick-room-site-'));
  t.after(() => rm(temp, { recursive: true, force: true }));
  const siteDir = join(temp, 'dist');
  await mkdir(join(siteDir, 'ru', 'repl'), { recursive: true });
  await writeFile(join(siteDir, 'ru', 'repl', 'index.html'), '<title>REPL</title>');
  await writeFile(join(siteDir, 'compiler.wasm'), Buffer.from([0, 97, 115, 109]));
  await writeFile(join(temp, 'private.txt'), 'private');
  await symlink(join(temp, 'private.txt'), join(siteDir, 'link'));
  await symlink(temp, join(siteDir, 'linked-dir'));
  const server = createRoomServer({ siteDir });
  server.listen(0, '127.0.0.1');
  await once(server, 'listening');
  t.after(() => new Promise(resolve => server.close(resolve)));
  const base = 'http://127.0.0.1:' + server.address().port;
  const page = await fetch(base + '/flick-lang/ru/repl/');
  assert.equal(page.status, 200);
  assert.match(page.headers.get('content-type'), /text\/html/);
  assert.equal(await page.text(), '<title>REPL</title>');
  const wasm = await fetch(base + '/flick-lang/compiler.wasm', { method: 'HEAD' });
  assert.equal(wasm.status, 200);
  assert.equal(wasm.headers.get('content-type'), 'application/wasm');
  assert.equal(wasm.headers.get('content-length'), '4');
  assert.equal(await wasm.text(), '');
  for (const path of ['/private.txt', '/flick-lang/%2e%2e%2fprivate.txt', '/flick-lang/link',
    '/flick-lang/linked-dir/private.txt', '/flick-lang/missing', '/flick-lang/%00']) {
    assert.equal((await fetch(base + path)).status, 404, path);
  }
  assert.equal((await fetch(base + '/flick-lang/ru/repl/', { method: 'POST' })).status, 405);
  assert.equal((await fetch(base + '/flick-rooms/v1/rooms', { method: 'POST' })).status, 201);
});
