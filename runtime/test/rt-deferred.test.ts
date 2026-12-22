import assert from "node:assert/strict";
import { test } from "node:test";

import { fail, raise } from "../src/rt/cause.ts";
import { parallelAll } from "../src/rt/concurrency.ts";
import * as Deferred from "../src/rt/effect/Deferred.ts";
import { flickInterrupt } from "../src/rt/effect/Fiber.ts";
import { type Owner, type Run, fiberSpawn, scopeRun } from "../src/rt/kernel.ts";
import { root, sleep } from "./rt-support.ts";

test("Deferred.into stores a suspended task's outcome once for every waiter", async () => {
  const deferred = Deferred.make();
  let runs = 0;
  const completed = await root(() => Deferred.into(deferred)(function* () {
    runs++;
    yield sleep(0);
    return 42;
  }));
  assert.equal(completed.cause, undefined);
  assert.equal(completed.value, true);
  assert.equal((await root(() => Deferred.await(deferred))).value, 42);
  assert.equal((await root(() => Deferred.await(deferred))).value, 42);
  assert.equal((await root(() => Deferred.into(deferred)(() => { runs++; return 0; }))).value, false);
  assert.equal(runs, 1);
});

test("Deferred.into preserves a typed failure for its waiter", async () => {
  const deferred = Deferred.make();
  const error = { message: "failed" };
  const completed = await root(() => Deferred.into(deferred)(() => raise(fail(error))));
  assert.equal(completed.cause, undefined);
  assert.equal(completed.value, true);
  assert.deepEqual((await root(() => Deferred.await(deferred))).cause, fail(error));
});

test("re-entrant interrupt during parallelAll fork drains every child fiber", async () => {
  const paused1 = Deferred.make();
  const paused0 = Deferred.make();
  const hold = Deferred.make();
  let entered = 0;
  let exited = 0;
  const worker = (idx: number) =>
    function* (): Run {
      entered++;
      try {
        if (idx === 1) {
          Deferred.succeed(undefined)(paused1);
          yield Deferred.await(hold);
        } else {
          yield Deferred.await(paused1);
          Deferred.succeed(undefined)(paused0);
          yield Deferred.await(hold);
        }
        return idx;
      } finally {
        exited++;
      }
    };
  const exit = await root(() =>
    scopeRun((owner: Owner): Run =>
      (function* (): Run {
        const child = fiberSpawn(owner, () => undefined, () => parallelAll(2, [worker(0), worker(1)]));
        yield Deferred.await(paused0);
        yield flickInterrupt(child);
        return { entered, exited };
      })(),
    ),
  );
  assert.equal(exit.cause, undefined);
  assert.deepEqual(exit.value, { entered: 2, exited: 2 });
});
