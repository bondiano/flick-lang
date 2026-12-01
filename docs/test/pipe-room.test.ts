import assert from "node:assert/strict";
import test, { type TestContext } from "node:test";
import { openPipeRoom } from "../src/repl/pipe-room.ts";
import { createPipeIdentity, makeAdmissionKeys, PIPE_ORIGIN, writePipe } from "../src/repl/pipe-wire.ts";
import type { RoomClient } from "../src/repl/room-transport.ts";
import { installPipeFixture } from "./helpers/pipe-fixture.ts";

type Link = Parameters<Parameters<RoomClient["start"]>[0]["join"]>[1];

async function participant(t: TestContext, invitation?: RoomClient) {
  const life = new AbortController();
  t.after(() => life.abort());
  const client = await openPipeRoom(PIPE_ORIGIN, invitation, life.signal);
  const links = new Map<string, Link>();
  const messages: string[] = [];
  const ended = Promise.withResolvers<string>();
  const joined = Promise.withResolvers<Link>();
  client.start({
    join(peer, link) { links.set(peer, link); joined.resolve(link); },
    data(_, text) { messages.push(text); },
    leave(peer) { links.delete(peer); },
    close(reason) { ended.resolve(reason); },
  });
  return { client, links, messages, ended: ended.promise, joined: joined.promise };
}

async function until(check: () => boolean) {
  for (let i = 0; i < 500 && !check(); i++) await new Promise(resolve => setTimeout(resolve, 10));
  assert.ok(check());
}

test("a class of twelve joins one invitation, shares the host, and leaves independently", async t => {
  installPipeFixture(t);
  const host = await participant(t);
  const admission = await makeAdmissionKeys(host.client);
  await writePipe(admission, "join", "not a public key", AbortSignal.timeout(2000));
  const guests = await Promise.all(Array.from({ length: 12 }, () => participant(t, host.client)));
  const links = await Promise.all(guests.map(g => g.joined));
  await until(() => host.links.size === 12);
  links.forEach((link, i) => link.send("cell " + i));
  await until(() => host.messages.length === 12);
  assert.equal(new Set(host.messages).size, 12);
  guests[0].client.close();
  await until(() => host.links.size === 11);
  for (const link of host.links.values()) link.send("shared result");
  await until(() => guests.slice(1).every(g => g.messages[0] === "shared result"));
  host.client.close();
  assert.ok((await Promise.all(guests.slice(1).map(g => g.ended))).every(reason => reason === "room-gone"));
});

test("a full room rejects the next guest and reuses a vacated place", async t => {
  installPipeFixture(t);
  const host = await participant(t);
  const guests = [];
  for (let i = 0; i < 32; i++) {
    const guest = await participant(t, host.client);
    await guest.joined;
    guests.push(guest);
  }
  const extra = await participant(t, host.client);
  assert.equal(await extra.ended, "room-full");
  guests[0].client.close();
  await until(() => host.links.size === 31);
  const replacement = await participant(t, host.client);
  await replacement.joined;
  await until(() => host.links.size === 32);
  host.client.close();
  await Promise.all([...guests.slice(1), replacement].map(g => g.ended));
});

test("an invite holder cannot admit guests by answering the admission mailbox", async t => {
  const piping = installPipeFixture(t);
  const controller = new AbortController();
  t.after(() => controller.abort());
  const room = await openPipeRoom(PIPE_ORIGIN, undefined, controller.signal);
  const admission = await makeAdmissionKeys(room);
  const mailbox = await admission.url("join");
  const guest = await participant(t, room);
  const stolen = await piping.fetch(mailbox); // The holder knows the signup mailbox.
  assert.ok((await stolen.arrayBuffer()).byteLength > 0);
  await until(() => piping.requests.some(r => r.method === "GET" && r.url !== mailbox && !r.url.endsWith("/version")));
  // Even the server can see the opaque reply URL, but it lacks the host private key.
  const reply = piping.requests.find(r => r.method === "GET" && r.url !== mailbox && !r.url.endsWith("/version"))!;
  await piping.fetch(reply.url, { method: "POST", body: await admission.seal("welcome", "A".repeat(32)) });
  assert.equal(await guest.ended, "room-gone");
  assert.equal(guest.links.size, 0);
});

test("an expired invitation times out and releases its pending requests", async t => {
  const piping = installPipeFixture(t);
  const timeout = AbortSignal.timeout.bind(AbortSignal);
  t.mock.method(AbortSignal, "timeout", (ms: number) => timeout(Math.min(ms, 400)));
  const host = await participant(t);
  host.client.close();
  const guest = await participant(t, host.client);
  await until(() => piping.pending() === 2);
  await until(() => piping.pending() === 0);
  assert.equal(await guest.ended, "room-gone");
});

test("a service failure prevents publication of a dead invitation", async t => {
  t.mock.method(globalThis, "fetch", async () => new Response(null, { status: 503 }));
  await assert.rejects(openPipeRoom(PIPE_ORIGIN, undefined, new AbortController().signal), /room-unreachable/);
});

test("a stalled or duplicated signup does not block the rest of the class", async t => {
  const piping = installPipeFixture(t);
  const host = await participant(t);
  const admission = await makeAdmissionKeys(host.client);
  const route = await admission.url("join");
  await piping.fetch(route, { method: "POST", body: new Uint8Array(30) });
  const slow = await createPipeIdentity();
  await writePipe(admission, "join", slow.publicKey, AbortSignal.timeout(2000));
  await writePipe(admission, "join", slow.publicKey, AbortSignal.timeout(2000));
  const underlying = globalThis.fetch;
  let loseReceipt = true;
  t.mock.method(globalThis, "fetch", async (input: RequestInfo | URL, init: RequestInit) => {
    const response = await underlying(input, init);
    if (loseReceipt && String(input) === route && init.method === "POST") {
      loseReceipt = false;
      throw new TypeError("receipt lost after peer received signup");
    }
    return response;
  });
  const guest = await participant(t, host.client);
  await guest.joined;
  await until(() => host.links.size === 1);
  host.client.close();
  assert.equal(await guest.ended, "room-gone");
  await until(() => piping.pending() === 0);
});

test("canceling a pending join stays silent and stops discovery", async t => {
  const piping = installPipeFixture(t);
  const life = new AbortController();
  const host = await openPipeRoom(PIPE_ORIGIN, undefined, life.signal);
  const guest = await openPipeRoom(PIPE_ORIGIN, host, life.signal);
  let events = 0;
  const event = () => { events++; };
  assert.equal(piping.pending(), 0);
  guest.start({ join: event, data: event, leave: event, close: event });
  await until(() => piping.pending() === 2);
  life.abort();
  await until(() => piping.pending() === 0);
  assert.equal(events, 0);
});

test("admission outages preserve active guests and the same invitation recovers", async t => {
  installPipeFixture(t);
  const host = await participant(t);
  const first = await participant(t, host.client);
  const link = await first.joined;
  const admission = await makeAdmissionKeys(host.client);
  const route = await admission.url("join");
  const underlying = globalThis.fetch;
  const now = Date.now.bind(Date);
  let failures = 0;
  t.mock.method(Date, "now", () => now() + failures * 40_000);
  t.mock.method(globalThis, "fetch", async (input: RequestInfo | URL, init: RequestInit) => {
    if (init.method === "GET" && String(input) === route && failures < 2) {
      failures++;
      return new Response(null, { status: 503 });
    }
    return underlying(input, init);
  });
  // Finish the already-waiting admission GET to exercise the next two polls.
  await writePipe(admission, "join", "invalid", AbortSignal.timeout(2000));
  await until(() => failures === 2);
  link.send("still here");
  await until(() => host.messages.includes("still here"));
  const next = await participant(t, host.client);
  await next.joined;
  await until(() => host.links.size === 2);
  host.client.close();
  assert.deepEqual(await Promise.all([first.ended, next.ended]), ["room-gone", "room-gone"]);
});

test("losing each handshake POST receipt after delivery leaves both peers connected", async t => {
  const piping = installPipeFixture(t);
  const host = await participant(t);
  const mailbox = await (await makeAdmissionKeys(host.client)).url("join");
  let lost = 0;
  t.mock.method(globalThis, "fetch", async (input: RequestInfo | URL, init: RequestInit) => {
    const res = await piping.fetch(input, init);
    if (init.method === "POST" && String(input) !== mailbox && res.ok && lost < 3) {
      lost++;
      throw new TypeError("receipt lost after delivery");
    }
    return res;
  });
  const guest = await participant(t, host.client);
  await until(() => host.links.size === 1 && guest.links.size === 1);
  assert.equal(lost, 3);
  guest.links.get("host")!.send("confirmed");
  await until(() => host.messages[0] === "confirmed");
  host.client.close();
  assert.equal(await guest.ended, "room-gone");
});
