import assert from "node:assert/strict";
import { test } from "node:test";

import { none, some } from "../src/core/data.ts";
import { type Exit, type Run, currentCtx, fail, fork, hasInterrupts, raise } from "../src/rt/kernel.ts";
import * as Latch from "../src/rt/effect/Latch.ts";
import * as Ref from "../src/rt/effect/SynchronizedRef.ts";
import { root } from "./rt-support.ts";

test("SynchronizedRef returns old, new and custom results, including optional writes", async () => {
  const ref = Ref.make(1);
  const run = async (op: (cell: typeof ref) => Run) => {
    const exit = await root(() => op(ref));
    assert.equal(exit.cause, undefined);
    return exit.value;
  };
  assert.equal(await run(Ref.getAndSet(2)), 1);
  assert.equal(await run(Ref.getAndUpdate(() => 3)), 2);
  assert.equal(await run(Ref.getAndUpdateSome(() => none)), 3);
  assert.equal(await run(Ref.modify((old) => [old, 4])), 3);
  assert.equal(await run(Ref.modifySome((old) => [old, some(5)])), 4);
  assert.equal(await run(Ref.modifySome(() => ["unchanged", none])), "unchanged");
  assert.equal(await run(Ref.updateSomeAndGet(() => none)), 5);
  assert.equal(await run(Ref.updateSome(() => some(6))), undefined);
  assert.equal(await run(Ref.updateAndGet((old) => Number(old) + 1)), 7);
  assert.equal(await run(Ref.update(() => 8)), undefined);
  assert.equal(await run(Ref.setAndGet(9)), 9);
  assert.equal(await run(Ref.set(10)), undefined);
  assert.equal(await run(Ref.getAndUpdateSomeEffect(() => some(11))), 10);
  assert.equal(await run(Ref.updateSomeEffect(() => none)), undefined);
  assert.equal(await run(Ref.modifySomeEffect((old) => [old, none])), 11);
  assert.equal(await run(Ref.updateSomeAndGetEffect(() => some(12))), 12);
  assert.equal(Ref.get(ref), 12);
});

test("a suspended write leaves reads available and serializes the following write", async () => {
  const ref = Ref.make(1);
  const gate = Latch.make();
  const started = Promise.withResolvers<void>();
  const writer = root(() => Ref.updateAndGetEffect(function* (old): Run {
    started.resolve();
    yield Latch.await(gate);
    return Number(old) + 1;
  })(ref));
  await started.promise;
  const second = root(() => Ref.modifySomeEffect(function* (old): Run {
    yield undefined;
    return [old, some(3)];
  })(ref));
  // Schedule the read after both writers have reached the latch.
  assert.equal((await root(() => Ref.get(ref))).value, 1);
  Latch.open(gate);
  assert.equal((await writer).value, 2);
  assert.equal((await second).value, 2);
  assert.equal(Ref.get(ref), 3);
});

test("failed and interrupted SynchronizedRef writers leave the value and unlock the next writer", async () => {
  const ref = Ref.make(10);
  const failed = await root(() => Ref.modifyEffect(() => raise(fail("denied")))(ref));
  assert.deepEqual(failed.cause, fail("denied"));
  const started = Promise.withResolvers<void>();
  const writer = fork(() => Ref.updateEffect(function* (): Run {
    started.resolve();
    yield Latch.await(Latch.make());
    return 99;
  })(ref), currentCtx());
  const interrupted = new Promise<Exit>((resolve) => writer.observe(resolve));
  await started.promise;
  const next = root(() => Ref.getAndUpdateEffect(() => 20)(ref));
  assert.equal((await root(() => Ref.get(ref))).value, 10);
  writer.interrupt(1);
  const exit = await interrupted;
  assert.ok(exit.cause !== undefined && hasInterrupts(exit.cause));
  assert.equal((await next).value, 10);
  assert.equal(Ref.get(ref), 20);
});

test("pure writes store opaque task values without interpreting them", async () => {
  const ref = Ref.make(0);
  let ran = false;
  const task = (function* (): Run {
    ran = true;
    yield undefined;
    return 0;
  })();
  assert.equal((await root(() => Ref.getAndSet(task)(ref))).value, 0);
  assert.equal(Ref.get(ref), task);
  const instruction = Latch.await(Latch.make(true));
  assert.equal((await root(() => Ref.modify(() => [42, instruction])(ref))).value, 42);
  assert.equal(Ref.get(ref), instruction);
  assert.equal(ran, false);
});

test("interrupting a queued writer cannot let another write bypass the active one", async () => {
  const ref = Ref.make(0);
  const gate = Latch.make();
  const started = Promise.withResolvers<void>();
  const first = root(() => Ref.updateEffect(function* (): Run {
    started.resolve();
    yield Latch.await(gate);
    return 1;
  })(ref));
  await started.promise;
  const waiting = fork(() => Ref.set(2)(ref), currentCtx());
  const stopped = new Promise<Exit>((resolve) => waiting.observe(resolve));
  const last = root(() => Ref.getAndSet(3)(ref));
  assert.equal((await root(() => Ref.get(ref))).value, 0);
  waiting.interrupt(1);
  const exit = await stopped;
  assert.ok(exit.cause !== undefined && hasInterrupts(exit.cause));
  assert.equal(Ref.get(ref), 0);
  Latch.open(gate);
  assert.equal((await first).cause, undefined);
  assert.equal((await last).value, 1);
  assert.equal(Ref.get(ref), 3);
});
