// The loans and copies of bytes on Effect, where a callback or a task that
// runs is an effect.
import assert from "node:assert/strict";
import { test } from "node:test";

import { Cause, Effect, Exit, Option } from "effect";

import { bytesFromHost, bytesToHost, bytesToList, foreignEffect, hostBytes, jsBufferLend, jsBufferMake } from "../src/index.ts";

test("a loan runs when its effect does, and reports memory that is gone", async () => {
  const buffer = jsBufferMake(2);
  let runs = 0;
  const lend = jsBufferLend(buffer, (slot) => { runs++; return slot.count; });
  assert.equal(runs, 0);
  assert.deepEqual([await Effect.runPromise(lend), runs], [2, 1]);
  const exit = await Effect.runPromiseExit(jsBufferLend(buffer, () => { buffer.transfer(); }));
  assert.ok(Exit.isFailure(exit) && Cause.hasDies(exit.cause));
});

test("a callback that runs gives its bytes when it has ended", async () => {
  const bytes = bytesFromHost(Uint8Array.from([1, 2]));
  const callback = (some: Option.Option<typeof bytes>) => Effect.delay(Effect.succeed(Option.getOrThrow(some)), 1);
  // oxlint-disable typescript/no-unsafe-type-assertion -- the plan says what the host gets
  const host = hostBytes(["function", [["option", 1]], 1, true], true, callback) as (
    some: Option.Option<Uint8Array>,
  ) => Effect.Effect<Uint8Array>;
  assert.deepEqual(await Effect.runPromise(host(Option.some(Uint8Array.from([7])))), Uint8Array.from([7]));
  const task = hostBytes(["task", 1], true, Effect.succeed(bytes)) as Effect.Effect<Uint8Array>;
  // oxlint-enable typescript/no-unsafe-type-assertion
  assert.deepEqual(await Effect.runPromise(task), bytesToHost(bytes));
});

test("the mapping sees bytes that are gone in what an effect gives", async () => {
  const detached = Uint8Array.from([1]);
  detached.buffer.transfer();
  const call = foreignEffect(() => Effect.succeed<unknown>(detached), String, bytesFromHost);
  assert.match(await Effect.runPromise(Effect.flip(call)), /the bytes of the host are gone/);
  const whole = foreignEffect(() => Effect.succeed<unknown>(Uint8Array.from([3])), String, bytesFromHost);
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- `read` made them bytes
  assert.deepEqual(bytesToList((await Effect.runPromise(whole)) as Parameters<typeof bytesToList>[0]), [3]);
});
