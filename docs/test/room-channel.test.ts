import assert from "node:assert/strict";
import { test, type TestContext } from "node:test";

import { RoomChannel } from "../src/repl/room-channel.ts";

function fixture(t: TestContext, failure: (side: number) => void = () => assert.fail("room link closed")) {
  type Factory = NonNullable<ConstructorParameters<typeof RoomChannel>[4]>;
  const received = [[], []] as [string[], string[]];
  const relay = [[], []] as [string[], string[]];
  const direct = [[], []] as [string[], string[]];
  const callbacks: Parameters<Factory>[0][] = [];
  const signals: string[] = [];
  const channels = [0, 1].map(side => new RoomChannel(side === 0, text => relay[side]!.push(text),
    text => received[side]!.push(text), () => failure(side), handlers => {
      callbacks[side] = handlers;
      return {
        async offer() { return "offer"; },
        async answer(code) { signals.push(code); return "answer"; },
        async accept(code) { signals.push(code); },
        send(text) { direct[side]!.push(text); }, close() {},
      };
    }));
  t.after(() => channels.forEach(channel => channel.close()));
  async function connect() {
    channels.forEach(c => c.start());
    await Promise.resolve();
    channels[1]!.receive(relay[0].pop()!);
    await Promise.resolve();
    channels[0]!.receive(relay[1].pop()!);
    assert.deepEqual(signals, ["offer", "answer"]);
    callbacks.forEach(c => c.open());
  }
  return { channels, received, relay, direct, callbacks, connect };
}

test("automatically negotiates WebRTC and delivers commands directly while HTTPS remains idle", async t => {
  const { channels, received, relay, direct, callbacks, connect } = fixture(t);
  await connect();
  channels[1]!.send("direct command");
  callbacks[0]!.message(direct[1].shift()!);
  callbacks[1]!.message(direct[0].shift()!);
  callbacks[1]!.close("disconnected");
  assert.deepEqual(received, [["direct command"], []]);
  assert.deepEqual(relay, [[], []]);
});

test("replays the unacknowledged direct window on disconnect while suppressing previously delivered commands", async t => {
  const { channels, received, relay, direct, callbacks, connect } = fixture(t);
  await connect();
  channels[1]!.send("accepted before disconnect");
  channels[1]!.send("lost in flight");
  callbacks[0]!.message(direct[1][0]!); // host accepted it; its acknowledgement was lost
  callbacks[1]!.close("disconnected");
  channels[1]!.send("sent after disconnect");
  for (const frame of relay[1]) channels[0]!.receive(frame);
  callbacks[0]!.message(direct[1][1]!); // late duplicate
  assert.deepEqual(received[0], ["accepted before disconnect", "lost in flight", "sent after disconnect"]);
});

test("an early direct frame overtaking the seed is retried in order when its acknowledgement times out", async t => {
  t.mock.timers.enable({ apis: ["setTimeout"] });
  const { channels, received, relay, direct, callbacks, connect } = fixture(t);
  channels[0]!.send("initial seed");
  const seed = relay[0].pop()!;
  await connect();
  channels[0]!.send("next cell");
  callbacks[1]!.message(direct[0].shift()!);
  assert.deepEqual(received[1], []);
  channels[1]!.receive(seed);
  t.mock.timers.tick(2500);
  channels[1]!.receive(relay[0].shift()!);
  assert.deepEqual(received[1], ["initial seed", "next cell"]);
});

test("established WebRTC carries both directions when its encrypted relay goes offline", async t => {
  const failed: number[] = [];
  const { channels, received, relay, direct, callbacks, connect } = fixture(t, side => failed.push(side));
  await connect();
  for (const channel of channels) channel.relayUnavailable();
  for (const side of [0, 1]) {
    const other = 1 - side;
    channels[side]!.send("cell " + side);
    callbacks[other]!.message(direct[side]!.shift()!);
    callbacks[side]!.message(direct[other]!.shift()!);
  }
  assert.deepEqual(received, [["cell 1"], ["cell 0"]]);
  assert.deepEqual(failed, []);
  callbacks[0]!.close("disconnected");
  callbacks[1]!.close("disconnected");
  assert.deepEqual(failed, [0, 1]);
  assert.deepEqual(relay, [[], []]);
});

test("losing the only usable path releases the peer before WebRTC opens", t => {
  const failed: number[] = [];
  const { channels } = fixture(t, side => failed.push(side));
  channels[0]!.relayUnavailable();
  assert.deepEqual(failed, [0]);
});
