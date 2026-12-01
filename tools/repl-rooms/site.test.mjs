import assert from 'node:assert/strict';
import { once } from 'node:events';
import { mkdir, mkdtemp, rm, symlink, writeFile } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import test from 'node:test';
import { createRoomServer } from './server.mjs';
import { classroomUrls } from './site.mjs';

test('site mode serves only regular published files at the origin root alongside the API', async t => {
  const temp = await mkdtemp(join(tmpdir(), 'flick-room-site-'));
  t.after(() => rm(temp, { recursive: true, force: true }));
  const siteDir = join(temp, 'dist');
  await mkdir(join(siteDir, 'ru', 'repl'), { recursive: true });
  await writeFile(join(siteDir, 'index.html'), '<title>Flick</title>');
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
  const home = await fetch(base + '/');
  assert.equal(home.status, 200);
  assert.equal(await home.text(), '<title>Flick</title>');
  const page = await fetch(base + '/ru/repl/');
  assert.equal(page.status, 200);
  assert.match(page.headers.get('content-type'), /text\/html/);
  assert.equal(await page.text(), '<title>REPL</title>');
  const wasm = await fetch(base + '/compiler.wasm', { method: 'HEAD' });
  assert.equal(wasm.status, 200);
  assert.equal(wasm.headers.get('content-type'), 'application/wasm');
  assert.equal(wasm.headers.get('content-length'), '4');
  assert.equal(await wasm.text(), '');
  for (const path of ['/private.txt', '/%2e%2e%2fprivate.txt', '/link',
    '/linked-dir/private.txt', '/missing', '/%00']) {
    assert.equal((await fetch(base + path)).status, 404, path);
  }
  assert.equal((await fetch(base + '/ru/repl/', { method: 'POST' })).status, 405);
  assert.equal((await fetch(base + '/flick-rooms/v1/rooms', { method: 'POST' })).status, 201);

  const legacy = await fetch(base + '/flick-lang/ru/repl/?demo=1', { redirect: 'manual' });
  assert.equal(legacy.status, 308);
  assert.equal(legacy.headers.get('location'), '/ru/repl/?demo=1');
});

test('the advertised classroom URL uses the root-mounted REPL', () => {
  assert.deepEqual(classroomUrls('127.0.0.1', 8787), ['http://127.0.0.1:8787/ru/repl/']);
});
