import assert from 'node:assert/strict';
import { once } from 'node:events';
import test from 'node:test';
import { createRoomServer } from './server.mjs';

async function fixture(t, options = {}) {
  const server = createRoomServer({ pollMs: 2000, ...options });
  server.listen(0, '127.0.0.1');
  await once(server, 'listening');
  t.after(() => {
    server.closeAllConnections();
    return new Promise(resolve => server.close(resolve));
  });
  const base = 'http://127.0.0.1:' + server.address().port + '/flick-rooms/v1';
  return (path, method = 'GET', token, data, extra = {}, signal) => fetch(base + path, {
    method, signal,
    headers: {
      ...(token && { authorization: 'Bearer ' + token }),
      ...(data && { 'content-type': 'application/json' }),
      ...extra,
    },
    body: data && JSON.stringify(data),
  });
}

test('health reports the API version and supported classroom size', async t => {
  const request = await fixture(t);
  const response = await request('/health');
  assert.equal(response.status, 200);
  assert.deepEqual(await response.json(), { service: 'flick-repl-rooms', version: 1, maxGuests: 32 });
});

async function room(t, options) {
  const request = await fixture(t, options);
  const created = await request('/rooms', 'POST');
  assert.equal(created.status, 201);
  const host = await created.json();
  const path = '/rooms/' + host.id;
  const call = (action, ...args) => request(path + '/' + action, ...args);
  async function join() {
    const response = await call('join', 'POST', host.invite);
    assert.equal(response.status, 201);
    return response.json();
  }
  return { host, call, join };
}

test('one reusable invitation admits a class; every member sends and receives in isolation', async t => {
  const { host, call, join } = await room(t);
  const guests = await Promise.all(Array.from({ length: 14 }, join));
  assert.equal(new Set(guests.map(g => g.token).concat(host.token, host.id, host.invite)).size, 17);
  assert.equal(new Set(guests.map(g => g.peer)).size, 14);
  const poll = (token, after) => call('poll?after=' + after, 'GET', token).then(r => r.json());
  const joins = (await poll(host.token, 0)).events;
  assert.deepEqual(joins.map(e => e.id), Array.from({ length: 14 }, (_, i) => i + 1));
  assert.deepEqual(joins.map(e => e.peer).sort(), guests.map(g => g.peer).sort());
  assert(joins.every(e => e.kind === 'join'));
  assert.deepEqual((await poll(host.token, 0)).events, joins);

  const waiting = guests.map(g => poll(g.token, 0));
  for (const [i, guest] of guests.entries()) {
    const data = 'response for pupil ' + i;
    const packet = { to: guest.peer, seq: i + 1, data };
    assert.equal((await call('send', 'POST', host.token, packet)).status, 204);
    assert.equal((await call('send', 'POST', host.token, packet)).status, 204);
    assert.equal((await call('send', 'POST', guest.token, { to: 'host', seq: 1, data: 'hello ' + i })).status, 204);
  }
  const guestMessages = await Promise.all(waiting);
  for (const [i, result] of guestMessages.entries()) {
    assert.deepEqual(result.events, [{ id: 1, kind: 'data', peer: 'host', data: 'response for pupil ' + i }]);
  }
  const messages = (await poll(host.token, 14)).events;
  assert.deepEqual(messages, guests.map((g, i) => ({ id: i + 15, kind: 'data', peer: g.peer, data: 'hello ' + i })));
  assert.deepEqual((await poll(host.token, 28)).events, []);
});

test('authorization, capacity, removal and closing pending polls', async t => {
  const { host, call, join } = await room(t, { pollMs: 2000 });
  assert.equal((await call('join', 'POST', host.token)).status, 403);
  assert.equal((await call('poll?after=0', 'GET', host.invite)).status, 403);
  const guests = await Promise.all(Array.from({ length: 32 }, join));
  const denied = await call('join', 'POST', host.invite);
  assert.equal(denied.status, 409);
  assert.deepEqual(await denied.json(), { error: 'room-full' });
  assert.equal((await call('peers/' + guests[1].peer, 'DELETE', guests[0].token)).status, 403);
  assert.equal((await call('send', 'POST', guests[0].token, { to: guests[1].peer, seq: 1, data: '' })).status, 403);
  const pending = guests.map(g => call('poll?after=0', 'GET', g.token));
  const overlapping = [pending[0], call('poll?after=0', 'GET', guests[0].token)];
  const { index, response } = await Promise.race(overlapping.map((request, index) =>
    request.then(response => ({ index, response }))));
  assert.equal(response.status, 409);
  assert.deepEqual(await response.json(), { error: 'poll-busy' });
  pending[0] = overlapping[1 - index];
  for (let i = 0; i < 2; i++) assert.equal((await call('peers/' + guests[0].peer, 'DELETE', host.token)).status, 204);
  assert.equal((await pending[0]).status, 410);
  const lost = { seq: 1, to: guests[0].peer, data: 'x' };
  for (let i = 0; i < 2; i++) {
    const response = await call('send', 'POST', host.token, lost);
    assert.equal(response.status, 410);
    assert.deepEqual(await response.json(), { error: 'peer-gone' });
  }
  const replacement = await join();
  assert.equal((await call('send', 'POST', host.token, { ...lost, seq: 2, to: replacement.peer })).status, 204);
  assert.equal((await call('member', 'DELETE', replacement.token)).status, 204);
  const changes = (await (await call('poll?after=0', 'GET', host.token)).json()).events;
  assert.deepEqual(changes.slice(-3).map(e => [e.kind, e.peer]), [
    ['leave', guests[0].peer], ['join', replacement.peer], ['leave', replacement.peer],
  ]);
  assert.equal((await call('member', 'DELETE', host.token)).status, 204);
  for (const response of await Promise.all(pending.slice(1))) {
    assert.equal(response.status, 410);
    assert.deepEqual(await response.json(), { error: 'room-gone' });
  }
  assert.equal((await call('join', 'POST', host.invite)).status, 410);
});

test('request origin must match exactly, and credentials are not ambient', async t => {
  const request = await fixture(t, { origins: ['https://school.example'] });
  for (const origin of ['https://school.example', 'https://flick-lang.dev', 'https://bondiano.github.io']) {
    const preflight = await request('/rooms', 'OPTIONS', null, null, { origin });
    assert.equal(preflight.status, 204);
    assert.equal(preflight.headers.get('access-control-allow-origin'), origin);
    assert.equal(preflight.headers.get('access-control-allow-credentials'), null);
  }
  const denied = await request('/rooms', 'POST', null, null, { origin: 'https://school.example.evil' });
  assert.equal(denied.status, 403);
  assert.equal(denied.headers.get('access-control-allow-origin'), null);
});

test('poll cursor, sequence, and UTF-8 data limit are enforced without consuming rejected sends', async t => {
  const { call, host, join } = await room(t);
  const guest = await join();
  const send = (seq, data) => call('send', 'POST', guest.token, { seq, to: 'host', data });
  assert.equal((await call('poll?after=2', 'GET', host.token)).status, 400);
  assert.equal((await send(2, 'x')).status, 409);
  const maxData = 'я'.repeat(512 * 1024);
  assert.equal((await send(1, maxData + 'x')).status, 413);
  assert.equal((await send(1, maxData)).status, 204);
  assert.equal((await send(1, 'changed')).status, 409);
  const poll = after => call('poll?after=' + after, 'GET', host.token);
  const first = await (await poll(0)).json();
  assert.equal(first.events[0].kind, 'join');
  const msg = await (await poll(1)).json();
  assert.equal(msg.events[0].data, maxData);
  assert.equal((await poll(0)).status, 409);
});

test('inactive host expires its room and resolves guest polls', async t => {
  const { host, call, join } = await room(t, { ttlMs: 200, pollMs: 2000 });
  const guest = await join();
  const pending = await call('poll?after=0', 'GET', guest.token);
  assert.equal(pending.status, 410);
  assert.deepEqual(await pending.json(), { error: 'room-gone' });
  assert.equal((await call('join', 'POST', host.invite)).status, 410);
});

test('full recipient queue can be freed and the rejected send retried exactly once', async t => {
  const { host, call, join } = await room(t);
  const guest = await join();
  const data = 'x'.repeat(1024 * 1024);
  const send = seq => call('send', 'POST', host.token, { seq, to: guest.peer, data });
  for (let seq = 1; seq <= 7; seq++) assert.equal((await send(seq)).status, 204);
  const blocked = await send(8);
  assert.equal(blocked.status, 429);
  assert.deepEqual(await blocked.json(), { error: 'queue-full' });
  const poll = after => call('poll?after=' + after, 'GET', guest.token).then(r => r.json());
  assert.equal((await poll(0)).events[0].id, 1);
  assert.equal((await poll(1)).events[0].id, 2);
  assert.equal((await send(8)).status, 204);
  assert.equal((await send(8)).status, 204);
});

test('aborting a waiting poll releases it and keeps messages available for replay', async t => {
  const { host, call, join } = await room(t);
  const guest = await join();
  const controllers = [new AbortController(), new AbortController()];
  const polls = controllers.map(c => call('poll?after=0', 'GET', guest.token, undefined, {}, c.signal));
  const first = await Promise.race(polls.map((p, index) => p.then(response => ({ index, response }))));
  assert.equal(first.response.status, 409);
  const waiting = 1 - first.index;
  controllers[waiting].abort();
  await assert.rejects(polls[waiting], { name: 'AbortError' });
  assert.equal((await call('send', 'POST', host.token, { seq: 1, to: guest.peer, data: 'next command' })).status, 204);
  const poll = () => call('poll?after=0', 'GET', guest.token).then(r => r.json());
  const expected = { events: [{ id: 1, kind: 'data', peer: 'host', data: 'next command' }] };
  assert.deepEqual(await poll(), expected);
  assert.deepEqual(await poll(), expected);
});
