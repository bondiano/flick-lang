import assert from "node:assert/strict";
import { test } from "node:test";

import { Effect, Exit, Fiber } from "effect";
import * as Headers from "effect/http/Headers";
import { type CloseEvent, type Reader, SocketError, SocketCloseError, type Writer } from "effect/socket/Socket";

import { isWebSocketUpgrade, WebSocket } from "../.assembled/effect/http/HttpWebSocket.ts";

test("a second fiber reading a WebSocket fails instead of hanging", async () => {
  const reader: Reader = {
    pull: Effect.never,
    upgrade: () => Effect.void,
  };
  const writer: Writer = {
    write: () => Effect.void,
    writeAll: () => Effect.void,
  };
  const socket = new WebSocket(reader, writer);
  const second = await Effect.runPromise(Effect.scoped(Effect.gen(function* () {
    const first = yield* Effect.forkScoped(socket.receive());
    yield* Effect.yieldNow;
    const outcome = yield* Effect.exit(socket.receive());
    yield* Fiber.interrupt(first);
    return outcome;
  })));
  assert.equal(Exit.isFailure(second), true, "the second reader is refused");
});

test("a WebSocket fails to send once it closed", async () => {
  const written: Array<Uint8Array | string | CloseEvent> = [];
  const reader: Reader = {
    pull: Effect.never,
    upgrade: () => Effect.void,
  };
  const writer: Writer = {
    write: (chunk) => {
      written.push(chunk);
      return Effect.void;
    },
    writeAll: () => Effect.void,
  };
  const socket = new WebSocket(reader, writer);
  // The effect is made before the close, as a handler that holds one and runs
  // it in a retry or a loop does, so only a check at run time sees the close.
  const prepared = socket.sendText("late");
  await Effect.runPromise(socket.close());
  const outcome = await Effect.runPromise(Effect.exit(prepared));
  assert.equal(Exit.isFailure(outcome), true, "a send after the close fails");
  assert.equal(written.length, 1, "only the close frame went out");
});

/** A reader whose pull fails with the close `code`. */
const closing = (code: number): Reader => ({
  pull: Effect.fail(new SocketError({ reason: new SocketCloseError({ code }) })),
  upgrade: () => Effect.void,
});

const quiet: Writer = {
  write: () => Effect.void,
  writeAll: () => Effect.void,
};

/** How a receive of a connection closed with `code` ends: "None" or "error". */
const receiveOf = (code: number): Effect.Effect<string> =>
  Effect.map(Effect.exit(new WebSocket(closing(code), quiet).receive()), (outcome) =>
    Exit.isSuccess(outcome) ? "None" : "error");

test("an orderly close is None and a failed connection is an error", async () => {
  const orderly = [1000, 1001, 1005, 1006, 3000, 4999];
  const failed = [1002, 1003, 1007, 1008, 1009, 1011, 1015];
  const outcomes = await Effect.runPromise(
    Effect.all([...orderly.map(receiveOf), ...failed.map(receiveOf)]),
  );
  assert.deepEqual(outcomes.slice(0, orderly.length), orderly.map(() => "None"));
  assert.deepEqual(outcomes.slice(orderly.length), failed.map(() => "error"));
});

test("only a WebSocket upgrade is a WebSocket request", () => {
  assert.equal(isWebSocketUpgrade(Headers.fromInput({ Upgrade: "h2c" })), false);
  assert.equal(
    isWebSocketUpgrade(Headers.fromInput({ Upgrade: "websocket", Connection: "keep-alive, Upgrade" })),
    true,
  );
});
