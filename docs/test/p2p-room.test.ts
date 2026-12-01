import assert from "node:assert/strict";
import { test, type TestContext } from "node:test";

import { openP2pRoom, P2P_ORIGIN } from "../src/repl/p2p-room.ts";
import { PeerTransport } from "../src/repl/peer-transport.ts";

// Capture PeerServer's standard envelope. The broker supplies src itself.
function fixture(t: TestContext) {
  const life = new AbortController();
  const sockets = new Map<string, Socket>();
  const frames: { src: string; dst: string; type: string; payload: { connectionId: string; sdp: { sdp: string } } }[] = [];
  let intercept: ((message: typeof frames[number]) => void) | undefined;
  class Socket {
    readonly id: string;
    readyState = 1;
    onmessage?: (event: { data: string }) => void;
    onclose?: () => void;
    constructor(url: string) {
      this.id = new URL(url).searchParams.get("id")!;
      sockets.set(this.id, this);
      queueMicrotask(() => this.receive({ type: "OPEN" }));
    }
    receive(value: object) { this.onmessage?.({ data: JSON.stringify(value) }); }
    send(text: string) {
      const msg = { ...JSON.parse(text), src: this.id };
      if (msg.type === "HEARTBEAT") return;
      frames.push(msg);
      if (intercept) intercept(msg);
      else sockets.get(msg.dst)?.receive(msg);
    }
    close() { sockets.delete(this.id); }
  }
  const rtc = Object.getOwnPropertyDescriptor(globalThis, "RTCPeerConnection");
  Object.defineProperty(globalThis, "RTCPeerConnection", { configurable: true, value: class {} });
  const ws = Object.getOwnPropertyDescriptor(globalThis, "WebSocket")!;
  Object.defineProperty(globalThis, "WebSocket", { ...ws, value: Socket });
  t.after(() => {
    life.abort();
    Object.defineProperty(globalThis, "WebSocket", ws);
    if (rtc) Object.defineProperty(globalThis, "RTCPeerConnection", rtc);
    else Reflect.deleteProperty(globalThis, "RTCPeerConnection");
  });
  const code = "flick-repl/1.SDP-with-private-candidate";
  const offer = t.mock.method(PeerTransport.prototype, "offer", async () => code);
  const answer = t.mock.method(PeerTransport.prototype, "answer", async (input: string) => {
    assert.equal(input, code); return code + "-answer";
  });
  const accepted = Promise.withResolvers<string>();
  t.mock.method(PeerTransport.prototype, "accept", async (input: string) => accepted.resolve(input));
  return { life, code, sockets, frames, offer, answer, accepted,
    intercept(callback: (msg: typeof frames[number]) => void) { intercept = callback; } };
}

const empty = { join() {}, data() {}, leave() {}, close() {} };

test("broker sees authenticated encrypted SDP only; replay under a different peer or connection is rejected", { timeout: 5000 }, async t => {
  const f = fixture(t);
  const host = await openP2pRoom(P2P_ORIGIN, undefined, f.life.signal);
  host.start(empty);
  const guest = await openP2pRoom(P2P_ORIGIN, host, f.life.signal);
  assert.equal(f.offer.mock.callCount(), 0);
  f.intercept(msg => {
    const receiver = f.sockets.get(msg.dst)!;
    if (msg.type === "OFFER") {
      receiver.receive({ ...msg, src: "0".repeat(32) });
      receiver.receive({ ...msg, payload: { ...msg.payload, connectionId: "1".repeat(32) } });
    }
    receiver.receive(msg);
  });
  guest.start(empty);
  assert.equal(await f.accepted.promise, f.code + "-answer");
  assert.equal(f.answer.mock.callCount(), 1);
  assert.deepEqual(f.frames.map(frame => frame.type), ["OFFER", "ANSWER"]);
  const visible = JSON.stringify(f.frames);
  assert.ok(!visible.includes(f.code));
  assert.ok(!visible.includes(host.invite));
});

test("host bounds all pending peers and the next guest gets an authenticated room-full reply", { timeout: 5000 }, async t => {
  const f = fixture(t);
  const host = await openP2pRoom(P2P_ORIGIN, undefined, f.life.signal);
  host.start(empty);
  const full = Promise.withResolvers<string>();
  for (let i = 0; i < 33; i++) {
    const guest = await openP2pRoom(P2P_ORIGIN, host, f.life.signal);
    guest.start({ ...empty, close: full.resolve });
  }
  assert.equal(await full.promise, "room-full");
  assert.equal(f.answer.mock.callCount(), 32);
});

test("the broker's expiry for the invited host ends a guest connection promptly", async t => {
  const f = fixture(t);
  const id = "a".repeat(32);
  const guest = await openP2pRoom(P2P_ORIGIN, { id, invite: "b".repeat(32) }, f.life.signal);
  f.intercept(msg => f.sockets.get(msg.src)!.receive({ type: "EXPIRE", src: id, dst: msg.src }));
  const closed = Promise.withResolvers<string>();
  guest.start({ ...empty, close: closed.resolve });
  assert.equal(await closed.promise, "room-gone");
});

test("failed direct negotiation releases guest resources after the handshake deadline", async t => {
  t.mock.timers.enable({ apis: ["setTimeout", "setInterval"] });
  const f = fixture(t);
  const guest = await openP2pRoom(P2P_ORIGIN, { id: "a".repeat(32), invite: "b".repeat(32) }, f.life.signal);
  const closed: string[] = [];
  guest.start({ ...empty, close: reason => closed.push(reason) });
  t.mock.timers.tick(40_001);
  assert.deepEqual(closed, ["room-no-route"]);
  assert.equal(f.sockets.size, 0);
  guest.close();
  assert.deepEqual(closed, ["room-no-route"]);
});

test("cancelled opening never registers a public peer", async t => {
  const f = fixture(t);
  f.life.abort();
  await assert.rejects(openP2pRoom(P2P_ORIGIN, undefined, f.life.signal), { name: "AbortError" });
  assert.equal(f.sockets.size, 0);
});
