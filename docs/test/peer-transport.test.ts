import assert from "node:assert/strict";
import { test, type TestContext } from "node:test";

import { PeerTransport } from "../src/repl/peer-transport.ts";

class Channel extends EventTarget {
  readonly label = "flick-repl/1";
  readonly ordered = true;
  readonly maxPacketLifeTime = null;
  readonly maxRetransmits = null;
  readyState: RTCDataChannelState = "open";
  bufferedAmount = 0;
  readonly packets: Uint8Array[] = [];
  send(packet: Uint8Array) { this.packets.push(packet.slice()); }
  close() {}
}

function fixture(t: TestContext, settingLocal = Promise.resolve()) {
  const channel = new Channel();
  class Connection extends EventTarget {
    readonly localDescription = { sdp: "m=application 9 UDP/DTLS/SCTP webrtc-datachannel\r\na=candidate:local" };
    readonly iceGatheringState = "complete";
    readonly sctp = { maxMessageSize: 64 };
    createDataChannel() { return channel; }
    setLocalDescription() { return settingLocal; }
    close() {}
  }
  const original = globalThis.RTCPeerConnection;
  Object.assign(globalThis, { RTCPeerConnection: Connection });
  const messages: string[] = [];
  const closes: string[] = [];
  const peer = new PeerTransport({ open() {}, message: s => messages.push(s), close: s => closes.push(s) });
  t.after(() => {
    peer.close();
    Object.assign(globalThis, { RTCPeerConnection: original });
  });
  return { peer, channel, messages, closes };
}

test("peer transport preserves UTF-8 across negotiated packet boundaries and rejects outgoing backlog", async t => {
  const { peer, channel, messages } = fixture(t);
  await peer.offer();
  const text = "\uFEFF" + "Привет 🌍".repeat(100);
  peer.send(text);
  peer.send("");
  assert.ok(channel.packets.length > 2);
  for (const packet of channel.packets) {
    assert.ok(packet.length <= 64);
    channel.dispatchEvent(new MessageEvent("message", { data: packet.buffer }));
  }
  assert.deepEqual(messages, [text, ""]);
  channel.bufferedAmount = 3 * 1024 * 1024;
  const count = channel.packets.length;
  assert.throws(() => peer.send("another phrase"), /buffer is full/);
  assert.throws(() => peer.send("🌍".repeat(262145)), /limited to 1 MiB/);
  assert.equal(channel.packets.length, count);
});

test("an oversized incoming frame closes once and later packets are ignored", async t => {
  const { peer, channel, messages, closes } = fixture(t);
  await peer.offer();
  const size = new ArrayBuffer(4);
  new DataView(size).setUint32(0, 3 * 1024 * 1024);
  channel.dispatchEvent(new MessageEvent("message", { data: size }));
  channel.dispatchEvent(new MessageEvent("message", { data: new ArrayBuffer(4) }));
  channel.dispatchEvent(new Event("close"));
  assert.deepEqual(closes, ["Invalid message from the peer."]);
  assert.deepEqual(messages, []);
});

test("a channel that closes before opening reports an unavailable direct route", async t => {
  const { peer, channel, closes } = fixture(t);
  channel.readyState = "connecting";
  await peer.offer();
  channel.dispatchEvent(new Event("close"));
  assert.deepEqual(closes, ["no-direct-route"]);
});

test("cancelling during SDP creation rejects promptly and detaches the old channel", async t => {
  const { promise, resolve } = Promise.withResolvers<void>();
  const { peer, channel, messages, closes } = fixture(t, promise);
  const offer = peer.offer();
  peer.close();
  await assert.rejects(offer, /connection was closed/);
  resolve();
  channel.dispatchEvent(new MessageEvent("message", { data: new ArrayBuffer(4) }));
  assert.deepEqual(messages, []);
  assert.deepEqual(closes, []);
});

async function classroomPair(t: TestContext, guestConfirms = true, hostConfirms = true) {
  const dropped: Array<string | Uint8Array> = [];
  class Endpoint extends Channel {
    readonly sent: Array<string | Uint8Array> = [];
    other!: Endpoint;
    override readyState: RTCDataChannelState = "connecting";
    override send(data: string | Uint8Array) {
      this.sent.push(data);
      // A receiver whose native channel is still connecting discards the frame.
      if (this.other.readyState !== "open") { dropped.push(data); return; }
      const payload = typeof data === "string" ? data : data.slice().buffer;
      queueMicrotask(() => this.other.dispatchEvent(new MessageEvent("message", { data: payload })));
    }
  }
  const guestChannel = new Endpoint();
  const hostChannel = new Endpoint();
  guestChannel.other = hostChannel;
  hostChannel.other = guestChannel;
  const connections: Connection[] = [];
  class Connection extends EventTarget {
    readonly localDescription = { sdp: "m=application 9 UDP/DTLS/SCTP webrtc-datachannel\r\na=candidate:local" };
    readonly iceGatheringState = "complete";
    readonly signalingState = "have-local-offer";
    constructor() { super(); connections.push(this); }
    createDataChannel() { return guestChannel; }
    async setLocalDescription() {}
    async setRemoteDescription() {}
    close() {}
  }
  const original = globalThis.RTCPeerConnection;
  Object.assign(globalThis, { RTCPeerConnection: Connection });
  const events: string[] = [];
  const seed = '{"type":"seed","cells":[]}';
  const guest = new PeerTransport({
    open: () => events.push("guest open"), message: text => events.push(text), close: reason => events.push(reason),
  }, { confirmOpen: guestConfirms });
  const host = new PeerTransport({
    open() { events.push("host open"); host.send(seed); }, message: text => events.push(text), close: reason => events.push(reason),
  }, { confirmOpen: hostConfirms });
  t.after(() => { guest.close(); host.close(); Object.assign(globalThis, { RTCPeerConnection: original }); });
  const offer = await guest.offer();
  const answer = await host.answer(offer);
  await guest.accept(answer);
  return { guest, host, guestChannel, hostChannel, dropped, events, seed,
    openGuest(notify = true) {
      guestChannel.readyState = "open";
      if (notify) guestChannel.dispatchEvent(new Event("open"));
    },
    openHost() {
      hostChannel.readyState = "open";
      connections[1]!.dispatchEvent(Object.assign(new Event("datachannel"), { channel: hostChannel }));
      hostChannel.dispatchEvent(new Event("open"));
    } };
}

for (const first of ["host", "guest"] as const) {
  test(`classroom delivers the seed once when the ${first} channel opens first`, async t => {
    const pair = await classroomPair(t);
    if (first === "host") pair.openHost(); else pair.openGuest();
    assert.deepEqual(pair.events, []);
    assert.deepEqual(pair.dropped, ["flick-repl/1/ready"]);
    if (first === "host") pair.openGuest(); else pair.openHost();
    await new Promise<void>(resolve => setImmediate(resolve));
    const marker = "flick-repl/1/ready";
    for (const channel of [pair.hostChannel, pair.guestChannel]) {
      channel.dispatchEvent(new MessageEvent("message", { data: marker }));
      assert.deepEqual(channel.sent.filter(frame => typeof frame === "string"), [marker, marker]);
    }
    assert.equal(pair.events.filter(event => event === "host open").length, 1);
    assert.deepEqual(pair.events.filter(event => event !== "host open"), ["guest open", pair.seed]);
    assert.ok(pair.hostChannel.sent.at(-1) instanceof Uint8Array);
  });
}

test("classroom accepts remote readiness before its local open notification and ignores frames after close", async t => {
  const pair = await classroomPair(t);
  pair.openGuest(false);
  pair.openHost();
  await new Promise<void>(resolve => setImmediate(resolve));
  pair.guestChannel.dispatchEvent(new Event("open"));
  assert.deepEqual(pair.events, ["guest open", "host open", pair.seed]);
  pair.guest.close();
  pair.guestChannel.dispatchEvent(new MessageEvent("message", { data: "flick-repl/1/ready" }));
  assert.deepEqual(pair.guestChannel.sent, ["flick-repl/1/ready"]);
});

test("a closing classroom link cannot send a seed or become ready afterwards", async t => {
  const pair = await classroomPair(t);
  pair.openHost();
  assert.throws(() => pair.host.send(pair.seed), /not connected/);
  pair.host.close();
  pair.openGuest();
  await new Promise<void>(resolve => setImmediate(resolve));
  assert.deepEqual(pair.events, []);
  assert.deepEqual(pair.hostChannel.sent, ["flick-repl/1/ready"]);
});

for (const legacy of ["host", "guest"] as const) {
  test(`classroom uses ordinary binary frames with a legacy ${legacy}`, async t => {
    const pair = await classroomPair(t, legacy !== "guest", legacy !== "host");
    pair.openGuest();
    pair.openHost();
    await new Promise<void>(resolve => setImmediate(resolve));
    assert.deepEqual(pair.events, ["guest open", "host open", pair.seed]);
    assert.deepEqual(pair.guestChannel.sent, []);
    assert.equal(pair.hostChannel.sent.length, 1);
    assert.ok(pair.hostChannel.sent[0] instanceof Uint8Array);
  });
}
