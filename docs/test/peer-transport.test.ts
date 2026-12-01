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
