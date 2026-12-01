import assert from "node:assert/strict";
import { test, type TestContext } from "node:test";
import { setTimeout as sleep } from "node:timers/promises";
import { openPipeLink } from "../src/repl/pipe-link.ts";
import { createPipeIdentity, makePeerKeys, newPipeSecret } from "../src/repl/pipe-wire.ts";
import { installPipeFixture } from "./helpers/pipe-fixture.ts";

async function until(check: () => boolean, timeout = 5000) {
  const end = Date.now() + timeout;
  while (!check()) {
    assert.ok(Date.now() < end, "timed out waiting for delivery");
    await sleep(10);
  }
}

async function pair(t: TestContext) {
  const fixture = installPipeFixture(t);
  const [host, guest] = await Promise.all([createPipeIdentity(), createPipeIdentity()]);
  const room = { id: host.publicKey, invite: newPipeSecret() };
  const hostKey = await makePeerKeys(host, guest.publicKey, room, guest.publicKey);
  const guestKey = await makePeerKeys(guest, host.publicKey, room, guest.publicKey);
  const life = new AbortController();
  t.after(() => life.abort());
  const hostFrames: string[] = [], guestFrames: string[] = [], closed: string[] = [];
  const hostLink = openPipeLink(hostKey, true, life.signal, {
    data: text => hostFrames.push(text), close: reason => closed.push(reason),
  });
  const guestLink = openPipeLink(guestKey, false, life.signal, {
    data: text => guestFrames.push(text), close: reason => closed.push(reason),
  });
  return { fixture, hostKey, life, hostFrames, guestFrames, closed, hostLink, guestLink };
}

test("classroom transports simultaneous ordered batches and closes its held requests", async t => {
  const p = await pair(t);
  const frames = ["🙂\r\n\0", "", "задание", '"'.repeat(1024 * 1024)];
  for (const frame of frames) p.hostLink.send(frame);
  p.guestLink.send("answer");
  await until(() => p.guestFrames.length === frames.length && p.hostFrames.length === 1);
  assert.deepEqual(p.guestFrames, frames);
  assert.deepEqual(p.hostFrames, ["answer"]);
  p.guestLink.close();
  await until(() => p.closed.includes("room-gone"));
  p.life.abort();
  await until(() => p.fixture.pending() === 0);
});

test("retries after a lost acknowledgment without delivering a frame twice", async t => {
  const p = await pair(t);
  const ack = await p.hostKey.url("link/guest/ack/1");
  const fetch = globalThis.fetch;
  let receipts = 0;
  t.mock.method(globalThis, "fetch", async (input: RequestInfo | URL, init?: RequestInit) => {
    const response = await fetch(input, init);
    if (String(input) === ack && (init?.method ?? "GET") === "GET" && ++receipts === 1) {
      throw new TypeError("lost response");
    }
    return response;
  });
  p.guestLink.send("first");
  await until(() => receipts >= 2);
  p.guestLink.send("second");
  await until(() => p.hostFrames.includes("second"));
  assert.deepEqual(p.hostFrames, ["first", "second"]);
  assert.deepEqual(p.closed, []);
});

test("reports queue overflow and releases the failed link", async t => {
  const p = await pair(t);
  const send = () => { for (let i = 0; i < 300; i++) p.hostLink.send("queued"); };
  assert.throws(send, /room-unreachable/);
  assert.deepEqual(p.closed, ["room-unreachable"]);
  p.life.abort();
  await until(() => p.fixture.pending() === 0);
});

test("host releases a guest that disappears without a close notification", async t => {
  t.mock.timers.enable({ apis: ["setInterval", "Date"] });
  const p = await pair(t);
  p.guestLink.close(false);
  t.mock.timers.tick(5 * 45_000);
  assert.deepEqual(p.closed, ["room-unreachable"]);
  assert.throws(() => p.hostLink.send("later"), /room-unreachable/);
});

test("recovers a completed POST when the receiving GET loses its response body", async t => {
  const p = await pair(t);
  const route = await p.hostKey.url("link/guest");
  const fetch = globalThis.fetch;
  let lost = false;
  t.mock.method(globalThis, "fetch", async (input: RequestInfo | URL, init?: RequestInit) => {
    const response = await fetch(input, init);
    if (!lost && String(input) === route && (init?.method ?? "GET") === "GET" && p.hostFrames.length) {
      lost = true;
      throw new TypeError("lost body after the server reported delivery to the sender");
    }
    return response;
  });
  p.guestLink.send("warm up");
  await until(() => p.hostFrames.length === 1);
  p.guestLink.send("run once");
  await until(() => p.hostFrames.length === 2, 15_000);
  assert.equal(lost, true);
  assert.deepEqual(p.hostFrames, ["warm up", "run once"]);
  assert.deepEqual(p.closed, []);
});
