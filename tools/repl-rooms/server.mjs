import { createHash, randomBytes } from 'node:crypto';
import { createServer } from 'node:http';
import { classroomUrls, staticSite } from './site.mjs';

const prefix = '/flick-rooms/v1/';
const maxGuests = 32;
const maxData = 1024 * 1024;
const maxBody = 6 * maxData + 1024; // JSON can encode one control byte as six ASCII bytes.
const maxQueueBytes = 8 * maxData;
const maxTotalBytes = 64 * maxData;
const maxEvents = 256;
const idPattern = /^[A-Za-z0-9_-]{1,256}$/;

function secret() {
  return randomBytes(24).toString('base64url');
}

function member(peer) {
  return {
    peer, token: secret(), seen: Date.now(), events: [], bytes: 0,
    cursor: 0, delivered: 0, lastSeq: 0, lastDigest: '', lastError: null, poll: null, sending: false,
  };
}

function reply(res, status, value) {
  if (res.destroyed || res.writableEnded) return;
  if (value === undefined) return res.writeHead(status).end();
  res.writeHead(status, { 'Content-Type': 'application/json; charset=utf-8' }).end(JSON.stringify(value));
}

function fail(res, status, error) {
  reply(res, status, { error });
}

async function messageBody(req) {
  if (req.headers['content-type']?.split(';')[0].trim() !== 'application/json') {
    throw [415, 'json-required'];
  }
  if (Number(req.headers['content-length']) > maxBody) throw [413, 'data-too-large'];
  const chunks = [];
  let length = 0;
  for await (const chunk of req.iterator({ destroyOnReturn: false })) {
    length += chunk.length;
    if (length > maxBody) throw [413, 'data-too-large'];
    chunks.push(chunk);
  }
  let body;
  try {
    body = JSON.parse(Buffer.concat(chunks).toString('utf8'));
  } catch {
    throw [400, 'invalid-message'];
  }
  if (!body || typeof body.data !== 'string' || typeof body.to !== 'string'
    || !idPattern.test(body.to) || !Number.isSafeInteger(body.seq) || body.seq < 1) {
    throw [400, 'invalid-message'];
  }
  if (Buffer.byteLength(body.data) > maxData) throw [413, 'data-too-large'];
  return body;
}

/** @param {{ origins?: string[], ttlMs?: number, pollMs?: number, siteDir?: string }} options */
export function createRoomServer({
  origins = (process.env.FLICK_ROOM_ORIGINS || '').split(','),
  ttlMs = 120_000,
  pollMs = 15_000,
  siteDir,
} = {}) {
  const serveSite = siteDir && staticSite(siteDir);
  const allowedOrigins = new Set(['https://flick-lang.dev', 'https://bondiano.github.io']);
  for (const value of origins) {
    const origin = value.trim();
    if (!origin) continue;
    const url = new URL(origin);
    if (!['https:', 'http:'].includes(url.protocol) || origin !== url.origin) {
      throw new Error('FLICK_ROOM_ORIGINS requires exact HTTP(S) origins');
    }
    allowedOrigins.add(origin);
  }
  const rooms = new Map();
  let totalBytes = 0;
  let outgoingBytes = 0;
  let activeBodies = 0;

  function deliver(person) {
    if (!person.poll) return;
    const { res, cleanup } = person.poll;
    cleanup();
    let bytes = 0;
    const batch = [];
    for (const entry of person.events) {
      if (batch.length >= 64 || (batch.length && bytes + entry.bytes > maxData)) break;
      batch.push(entry.json);
      bytes += entry.bytes;
    }
    if (outgoingBytes + bytes > maxTotalBytes) return fail(res, 429, 'server-busy');
    if (batch.length) person.delivered = Math.max(person.delivered, person.events[batch.length - 1].id);
    person.sending = true;
    outgoingBytes += bytes;
    function flushed() {
      person.sending = false;
      outgoingBytes -= bytes;
      res.off('finish', flushed);
      res.off('close', flushed);
    }
    res.once('finish', flushed);
    res.once('close', flushed);
    res.writeHead(200, { 'Content-Type': 'application/json; charset=utf-8' });
    res.end('{"events":[' + batch.join(',') + ']}');
  }

  function enqueue(person, kind, peer, data) {
    const id = person.cursor + 1;
    const json = JSON.stringify({ id, kind, peer, data });
    const bytes = Buffer.byteLength(json);
    // Each admitted guest can contribute one final leave while the host queue is full.
    if (kind !== 'leave' && (person.events.length >= maxEvents
      || person.bytes + bytes > maxQueueBytes || totalBytes + bytes > maxTotalBytes)) return false;
    person.cursor = id;
    person.events.push({ id, bytes, json });
    person.bytes += bytes;
    totalBytes += bytes;
    deliver(person);
    return true;
  }

  function discard(person, error) {
    if (person.poll) {
      const { res, cleanup } = person.poll;
      cleanup();
      fail(res, 410, error);
    }
    totalBytes -= person.bytes;
    person.bytes = 0;
    person.events.length = 0;
  }

  function closeRoom(room) {
    rooms.delete(room.id);
    discard(room.host, 'room-gone');
    for (const guest of room.guests.values()) discard(guest, 'room-gone');
    room.guests.clear();
  }

  function leave(room, guest) {
    room.guests.delete(guest.peer);
    discard(guest, 'peer-gone');
    enqueue(room.host, 'leave', guest.peer);
  }

  function expire(room) {
    const deadline = Date.now() - ttlMs;
    if (room.host.seen <= deadline) return closeRoom(room);
    for (const guest of room.guests.values()) {
      if (guest.seen <= deadline) leave(room, guest);
    }
  }

  function poll(person, res, rawCursor) {
    const after = Number(rawCursor);
    if (!/^\d+$/.test(rawCursor ?? '') || !Number.isSafeInteger(after) || after > person.delivered) {
      return fail(res, 400, 'invalid-cursor');
    }
    if (person.poll || person.sending) return fail(res, 409, 'poll-busy');
    if (after < (person.events[0]?.id ?? person.cursor + 1) - 1) return fail(res, 409, 'stale-cursor');
    while (person.events.length && person.events[0].id <= after) {
      const { bytes } = person.events.shift();
      person.bytes -= bytes;
      totalBytes -= bytes;
    }
    const timer = setTimeout(() => deliver(person), Math.min(pollMs, 20_000));
    function cleanup() {
      clearTimeout(timer);
      person.poll = null;
      res.off('close', cleanup);
    }
    person.poll = { res, cleanup };
    res.once('close', cleanup);
    if (person.events.length) deliver(person);
  }

  async function send(room, sender, req, res) {
    if (activeBodies >= 8) return fail(res, 429, 'server-busy');
    let body;
    activeBodies++;
    try {
      body = await messageBody(req);
    } finally {
      activeBodies--;
    }
    if (!rooms.has(room.id)) return fail(res, 410, 'room-gone');
    if (sender !== room.host && !room.guests.has(sender.peer)) return fail(res, 410, 'peer-gone');
    const { to, seq, data } = body;
    const isHost = sender === room.host;
    if ((isHost && to === 'host') || (!isHost && to !== 'host')) return fail(res, 403, 'room-denied');
    const digest = createHash('sha256').update(to).update('\0').update(data, 'utf16le').digest('base64');
    if (seq === sender.lastSeq && digest === sender.lastDigest) {
      return sender.lastError ? fail(res, 410, sender.lastError) : reply(res, 204);
    }
    if (seq !== sender.lastSeq + 1) return fail(res, 409, 'invalid-sequence');
    const recipient = isHost ? room.guests.get(to) : room.host;
    if (recipient && !enqueue(recipient, 'data', sender.peer, data)) return fail(res, 429, 'queue-full');
    sender.lastSeq = seq;
    sender.lastDigest = digest;
    sender.lastError = recipient ? null : 'peer-gone';
    return recipient ? reply(res, 204) : fail(res, 410, 'peer-gone');
  }

  async function handle(req, res) {
    res.setHeader('Cache-Control', 'no-store');
    res.setHeader('Vary', 'Origin');
    res.setHeader('X-Content-Type-Options', 'nosniff');
    const origin = req.headers.origin;
    if (origin) {
      // Fetch Metadata preserves the browser's same-origin decision across a TLS terminator.
      const site = req.headers['sec-fetch-site'];
      const host = req.headers.host;
      const sameOrigin = (site === 'same-origin' && (origin === 'https://' + host || origin === 'http://' + host))
        || (site === undefined && origin === 'http://' + host);
      if (!sameOrigin && !allowedOrigins.has(origin)) return fail(res, 403, 'room-denied');
      res.setHeader('Access-Control-Allow-Origin', origin);
    }
    const url = new URL(req.url, 'http://localhost');
    if (!url.pathname.startsWith(prefix)) {
      if (serveSite) return serveSite(req, res, url);
      return fail(res, 404, 'not-found');
    }
    if (req.method === 'OPTIONS') {
      res.setHeader('Access-Control-Allow-Methods', 'GET, POST, DELETE, OPTIONS');
      res.setHeader('Access-Control-Allow-Headers', 'Authorization, Content-Type');
      return reply(res, 204);
    }
    const [resource, id, action, peer, ...extra] = url.pathname.slice(prefix.length).split('/');
    if (resource === 'health' && id === undefined && req.method === 'GET') {
      return reply(res, 200, { service: 'flick-repl-rooms', version: 1, maxGuests });
    }
    if (resource !== 'rooms' || extra.length) return fail(res, 404, 'not-found');
    if (id === undefined && req.method === 'POST') {
      if (rooms.size >= 64) return fail(res, 429, 'server-busy');
      const room = { id: secret(), invite: secret(), host: member('host'), guests: new Map() };
      rooms.set(room.id, room);
      return reply(res, 201, { id: room.id, invite: room.invite, token: room.host.token });
    }
    const room = rooms.get(id);
    if (room) expire(room);
    if (!rooms.has(id)) return fail(res, 410, 'room-gone');
    const token = /^Bearer ([A-Za-z0-9_-]+)$/.exec(req.headers.authorization || '')?.[1];
    if (action === 'join' && peer === undefined && req.method === 'POST') {
      if (token !== room.invite) return fail(res, 403, 'room-denied');
      if (room.guests.size >= maxGuests) return fail(res, 409, 'room-full');
      const guest = member(secret());
      if (!enqueue(room.host, 'join', guest.peer)) return fail(res, 429, 'queue-full');
      room.guests.set(guest.peer, guest);
      return reply(res, 201, { peer: guest.peer, token: guest.token });
    }
    const person = token === room.host.token ? room.host : Array.from(room.guests.values()).find(g => g.token === token);
    if (!person) return fail(res, 403, 'room-denied');
    person.seen = Date.now();
    if (req.method === 'DELETE' && action === 'peers' && peer) {
      if (person !== room.host) return fail(res, 403, 'room-denied');
      const guest = room.guests.get(peer);
      if (guest) leave(room, guest);
      return reply(res, 204);
    }
    if (peer !== undefined) return fail(res, 404, 'not-found');
    if (req.method === 'GET' && action === 'poll') return poll(person, res, url.searchParams.get('after'));
    if (req.method === 'POST' && action === 'send') return send(room, person, req, res);
    if (req.method === 'DELETE' && action === 'member') {
      if (person === room.host) closeRoom(room);
      else leave(room, person);
      return reply(res, 204);
    }
    return fail(res, 404, 'not-found');
  }

  const server = createServer({ requestTimeout: 30_000, headersTimeout: 15_000 }, (req, res) => {
    handle(req, res).catch(error => {
      res.shouldKeepAlive = false;
      fail(res, ...(Array.isArray(error) ? error : [400, 'invalid-request']));
      req.resume();
    });
  });
  server.maxConnections = 512;
  server.setTimeout(30_000);
  const timer = setInterval(() => {
    for (const room of rooms.values()) expire(room);
  }, Math.min(ttlMs, 15_000)).unref();
  server.once('close', () => {
    clearInterval(timer);
    for (const room of rooms.values()) closeRoom(room);
  });
  return server;
}

if (import.meta.main) {
  const siteDir = process.env.SITE_DIR;
  const server = createRoomServer({ siteDir });
  server.listen(Number(process.env.PORT || 8787), process.env.HOST || '127.0.0.1', () => {
    if (siteDir) {
      const { address, port } = server.address();
      for (const url of classroomUrls(address, port)) console.log(url);
    }
  });
}
