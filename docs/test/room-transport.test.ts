import assert from "node:assert/strict";
import { once } from "node:events";
import type { AddressInfo } from "node:net";
import { test, type TestContext } from "node:test";

import { openClassroom, type RoomClient } from "../src/repl/room-transport.ts";
import { createRoomServer } from "../../tools/repl-rooms/server.mjs";

type Callbacks = Parameters<RoomClient["start"]>[0];
type Link = Parameters<Callbacks["join"]>[1];

async function fixture(t: TestContext) {
  const server = createRoomServer({ pollMs: 200 });
  server.listen(0, "127.0.0.1");
  await once(server, "listening");
  const origin = "http://127.0.0.1:" + (server.address() as AddressInfo).port;
  const life = new AbortController();
  t.after(() => {
    life.abort();
    server.closeAllConnections();
    return new Promise<void>(resolve => server.close(() => resolve()));
  });
  const host = await openClassroom(origin, undefined, life.signal);
  return { host, join: () => openClassroom(origin, host, life.signal) };
}

test("twelve guests share one invitation and keep exchanging frames after one leaves", { timeout: 8000 }, async t => {
  const { host, join } = await fixture(t);
  const links = new Map<string, Link>();
  const allJoined = Promise.withResolvers<void>();
  const left = Promise.withResolvers<string>();
  const hostMessages: string[] = [];
  host.start({
    join(peer, link) {
      links.set(peer, link);
      if (links.size === 12) allJoined.resolve();
    },
    data(peer, data) {
      hostMessages.push(data);
      links.get(peer)!.send("ack " + data);
    },
    leave(peer) { links.delete(peer); left.resolve(peer); },
    close(reason) { assert.fail(reason); },
  });
  const guests = await Promise.all(Array.from({ length: 12 }, () => join()));
  await allJoined.promise;
  const received = guests.map(() => Promise.withResolvers<string>());
  guests.forEach((guest, index) => {
    guest.start({
      join(peer, link) { assert.equal(peer, "host"); link.send("guest " + index); },
      data(peer, text) { assert.equal(peer, "host"); received[index]!.resolve(text); },
      leave() {}, close(reason) { assert.fail(reason); },
    });
  });
  assert.deepEqual(await Promise.all(received.map(r => r.promise)), guests.map((_, i) => "ack guest " + i));
  assert.equal(new Set(hostMessages).size, 12);
  guests[0]!.close();
  assert.ok(await left.promise);
  assert.equal(links.size, 11);
  const again = Promise.withResolvers<string>();
  received[11] = again;
  for (const link of links.values()) link.send("still here");
  assert.equal(await again.promise, "still here");
});

test("retries a lost send acknowledgement without duplicating or reordering guest input", { timeout: 5000 }, async t => {
  const { host, join } = await fixture(t);
  const guest = await join();
  const original = globalThis.fetch;
  const sequences: number[] = [];
  t.mock.method(globalThis, "fetch", async (url: string, init: RequestInit) => {
    assert.equal(init.credentials, "omit");
    assert.equal(init.referrerPolicy, "no-referrer");
    assert.equal(init.redirect, "error");
    const response = await original(url, init);
    if (url.endsWith("/send")) {
      sequences.push(JSON.parse(init.body as string).seq);
      if (sequences.length === 1) throw new TypeError("response lost after server accepted the input");
    }
    return response;
  });
  const input: string[] = [];
  const delivered = Promise.withResolvers<void>();
  host.start({
    join() {}, data(_, text) { input.push(text); if (text === "second") delivered.resolve(); },
    close(reason) { assert.fail(reason); }, leave() {},
  });
  guest.start({
    join(_, link) { link.send("first"); link.send("second"); }, data() {},
    close(reason) { assert.fail(reason); }, leave() {},
  });
  await delivered.promise;
  assert.deepEqual(input, ["first", "second"]);
  // The host poll may finish before the sender receives the second acknowledgement.
  assert.deepEqual(sequences.slice(0, 2), [1, 1]);
});

test("an in-flight send to a departing guest advances the host sequence for other guests", { timeout: 5000 }, async t => {
  const { host, join } = await fixture(t);
  const links: Link[] = [];
  const firstJoin = Promise.withResolvers<void>();
  const bothJoined = Promise.withResolvers<void>();
  const left = Promise.withResolvers<void>();
  host.start({
    join(_, link) {
      links.push(link);
      if (links.length === 1) firstJoin.resolve();
      if (links.length === 2) bothJoined.resolve();
    },
    leave() { left.resolve(); }, data() {}, close(reason) { assert.fail(reason); },
  });
  const first = await join();
  await firstJoin.promise;
  const second = await join();
  await bothJoined.promise;
  const received = Promise.withResolvers<string>();
  second.start({
    join() {}, data(_, text) { received.resolve(text); }, leave() {}, close(reason) { assert.fail(reason); },
  });

  const original = globalThis.fetch;
  const sending = Promise.withResolvers<void>();
  const resume = Promise.withResolvers<void>();
  const sent: [number, number][] = [];
  t.mock.method(globalThis, "fetch", async (url: string, init: RequestInit) => {
    if (!url.endsWith("/send")) return original(url, init);
    const { seq } = JSON.parse(init.body as string);
    if (seq === 1) { sending.resolve(); await resume.promise; }
    const response = await original(url, init);
    sent.push([seq, response.status]);
    return response;
  });

  links[0]!.send("too late");
  await sending.promise;
  links[1]!.send("next guest");
  first.close();
  await left.promise;
  resume.resolve();
  assert.equal(await received.promise, "next guest");
  assert.deepEqual(sent[0], [1, 410]);
});

test("HTTPS REPL rejects HTTP room invitations before sending their credentials", async t => {
  const location = Object.getOwnPropertyDescriptor(globalThis, "location");
  Object.defineProperty(globalThis, "location", { configurable: true, value: new URL("https://class.example/") });
  t.after(() => {
    if (location) Object.defineProperty(globalThis, "location", location);
    else Reflect.deleteProperty(globalThis, "location");
  });
  const fetch = t.mock.method(globalThis, "fetch", () => { throw new Error("unexpected request"); });
  for (const url of ["http://localhost:8787", "http://class.example", "http://127.0.0.1"]) {
    await assert.rejects(openClassroom(url, { id: "room", invite: "secret" }, new AbortController().signal), /room-unreachable/);
  }
  assert.equal(fetch.mock.callCount(), 0);
});
