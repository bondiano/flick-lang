import assert from "node:assert/strict";
import { test } from "node:test";

import {
  bounded,
  dropping,
  end,
  flickOfferOwned,
  flickOfferOwnedOrCancel,
  flickTake,
  offer,
  offerAll,
  type Queue,
} from "../src/rt/effect/Queue.ts";
import { fail, hasInterrupts } from "../src/rt/cause.ts";
import { asExit, exitOf, isRun, type Run, yieldNow } from "../src/rt/fiber.ts";
import { flickInterrupt } from "../src/rt/effect/Fiber.ts";
import { fiberSpawn, scopeRun } from "../src/rt/owner.ts";
import { root } from "./rt-support.ts";

const ITEMS = 5000;

function* produceOneByOne(q: Queue): Run {
  for (let i = 1; i <= ITEMS; i++) yield offer(i)(q);
  return undefined;
}

function* produceInBatches(q: Queue): Run {
  for (let i = 1; i <= ITEMS; i += 3) {
    const batch = [i, i + 1, i + 2].filter((n) => n <= ITEMS);
    yield offerAll(batch)(q);
  }
  return undefined;
}

/** The value of a `Some`; fails on anything else. */
const someNumber = (option: unknown): number => {
  if (typeof option === "object" && option !== null && "_tag" in option && option._tag === "Some" && "value" in option && typeof option.value === "number") {
    return option.value;
  }
  return assert.fail(`expected Some of a number, got ${String(option)}`);
};

function* consume(q: Queue): Run {
  let sum = 0;
  for (let left = ITEMS; left > 0; left--) {
    sum += someNumber(yield flickTake(q));
  }
  return sum;
}

// An offer that found the queue full used to register only after a pause of the
// driver, so a take in between left free room, a waiting offer and a waiting taker.
for (const capacity of [1, 2]) {
  for (const [name, produce] of [
    ["offer", produceOneByOne],
    ["offerAll", produceInBatches],
  ] as const) {
    test(`two fibers hand ${ITEMS} messages through bounded(${capacity}) with ${name}`, { timeout: 10_000 }, async () => {
      const q = bounded(capacity);
      const [produced, consumed] = await Promise.all([root(() => produce(q)), root(() => consume(q))]);
      assert.equal(produced.cause, undefined);
      assert.equal(consumed.cause, undefined);
      assert.equal(consumed.value, (ITEMS * (ITEMS + 1)) / 2);
    });
  }
}

/**
 * Steps `run` up to the wait it yields when the queue is full, does `meanwhile`
 * as another fiber would during a pause of the driver, then steps the wait:
 * it must settle without suspending; what `run` returns.
 */
const overtaken = (run: Run, meanwhile: () => void): unknown => {
  const first = run.next();
  assert.equal(first.done, false);
  const wait = first.value;
  assert.ok(isRun(wait), "a full queue makes the offer wait");
  meanwhile();
  const settled = wait.next();
  assert.equal(settled.done, true, "the wait settles in the step that would register it");
  const last = run.next(settled.value);
  assert.equal(last.done, true);
  return last.value;
};

test("an offer overtaken by a take goes in instead of waiting", () => {
  const q = bounded(1);
  q.offerNow(1);
  assert.equal(overtaken(offer(2)(q), () => q.takeNow()), true);
  assert.deepEqual(q.messages, [2]);
  assert.equal(q.offers.length, 0);
});

test("offerAll overtaken by takes puts in the rest instead of waiting", () => {
  const q = bounded(3);
  q.offerAllNow([1, 2, 3]);
  assert.deepEqual(
    overtaken(offerAll([4, 5])(q), () => {
      q.takeNow();
      q.takeNow();
    }),
    [],
  );
  assert.deepEqual(q.messages, [3, 4, 5]);
  assert.equal(q.offers.length, 0);
});

test("an offer overtaken by a shutdown fails instead of waiting", () => {
  const q = bounded(1);
  q.offerNow(1);
  assert.equal(overtaken(offer(2)(q), () => q.shutdown()), false);
  assert.equal(q.offers.length, 0);
});

test("offerAll overtaken by an end gives back what it did not add", () => {
  const q = bounded(1);
  q.offerNow(1);
  assert.deepEqual(overtaken(offerAll([2, 3])(q), () => q.failCause(fail("closed"))), [2, 3]);
  assert.equal(q.offers.length, 0);
});

test("offerOwnedOrCancel preserves counted release on rejection, pre-acceptance cancel, and post-acceptance handoff", async () => {
  // 1. Rejection on dropping/ended queue returns Err(token) for caller recovery.
  const qDrop = dropping(1);
  qDrop.offerNow("fill");
  let dropReleases = 0;
  let dropCancels = 0;
  const dropRes = await root(function* (): Run {
    const res = yield flickOfferOwnedOrCancel(() => {
      dropCancels += 1;
    }, "tok-drop")(qDrop);
    assert.deepEqual(res, { _tag: "Failure", failure: "tok-drop" });
    if (res._tag === "Failure" && res.failure === "tok-drop") dropReleases += 1;
    return res._tag;
  });
  assert.equal(dropRes.cause, undefined);
  assert.equal(dropRes.value, "Failure");
  assert.equal(dropReleases, 1);
  assert.equal(dropCancels, 0);

  // 2. Pre-acceptance cancellation withdraws offer and runs onCancel exactly once.
  const qPre = bounded(1);
  qPre.offerNow("fill");
  const releases = new Map<string, number>();
  const release = (tok: string): void => {
    releases.set(tok, (releases.get(tok) ?? 0) + 1);
  };
  let preCancelCalled = 0;
  const preExit = await root(function* (): Run {
    return yield scopeRun(function* (owner): Run {
      const child = fiberSpawn(
        owner,
        () => undefined,
        function* (): Run {
          return yield flickOfferOwnedOrCancel((tok) => {
            preCancelCalled += 1;
            release(String(tok));
          }, "tok-pre")(qPre);
        },
      );
      // Let child park in qPre.offers, then interrupt before any consumer takes.
      while (qPre.offers.length === 0) yield yieldNow();
      assert.equal(qPre.offers.length, 1);
      yield flickInterrupt(child);
      const first = yield flickTake(qPre);
      end(qPre);
      const second = yield flickTake(qPre);
      return [first, second];
    });
  });
  assert.equal(preExit.cause, undefined);
  assert.equal(preCancelCalled, 1);
  assert.equal(releases.get("tok-pre"), 1);
  assert.deepEqual(preExit.value, [
    { _tag: "Some", value: "fill" },
    { _tag: "None" },
  ]);

  // 3. Post-acceptance handoff: consumer takes "fill" and admits "tok-post"
  // before producer is interrupted — onCancel does not run and consumer releases once.
  const qPost = bounded(1);
  qPost.offerNow("fill");
  let postCancelCalled = 0;
  const postExit = await root(function* (): Run {
    return yield scopeRun(function* (owner): Run {
      const child = fiberSpawn(
        owner,
        () => undefined,
        function* (): Run {
          return yield flickOfferOwnedOrCancel((tok) => {
            postCancelCalled += 1;
            release(String(tok));
          }, "tok-post")(qPost);
        },
      );
      // Wait for child to park on full queue.
      while (qPost.offers.length === 0) yield yieldNow();
      assert.equal(qPost.offers.length, 1);
      // Consumer takes "fill", moving "tok-post" into qPost.messages (accepted!).
      const filler = yield flickTake(qPost);
      assert.deepEqual(filler, { _tag: "Some", value: "fill" });
      // Interrupt producer immediately after acceptance.
      yield flickInterrupt(child);
      const handed = yield flickTake(qPost);
      assert.deepEqual(handed, { _tag: "Some", value: "tok-post" });
      if (handed._tag === "Some" && handed.value !== undefined) release(handed.value);
      return handed;
    });
  });
  assert.equal(postExit.cause, undefined);
  assert.equal(postCancelCalled, 0);
  assert.equal(releases.get("tok-post"), 1);
  assert.deepEqual(postExit.value, { _tag: "Some", value: "tok-post" });

  // 4. Closed queue returns Err(token) on flickOfferOwned too.
  const qClosed = bounded(1);
  end(qClosed);
  const closedExit = await root(function* (): Run {
    return yield exitOf(() => flickOfferOwned("tok-closed")(qClosed));
  });
  const ex = asExit(closedExit.value);
  assert.equal(ex.cause, undefined);
  assert.deepEqual(ex.value, { _tag: "Failure", failure: "tok-closed" });
  assert.equal(hasInterrupts(fail("x")), false);
});
