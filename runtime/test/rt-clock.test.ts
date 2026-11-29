// The kernel's clock: sleeps, timeouts and schedules wait on the clock in the
// evidence, and a test clock wakes its sleepers in order as it moves, each
// with what it scheduled run before the clock moves on.
import assert from "node:assert/strict";
import { test } from "node:test";

import { fail } from "../src/rt/cause.ts";
import { CLOCK, MAX_TIMEOUT_MS, TestClock, clock } from "../src/rt/clock.ts";
import { timeout } from "../src/rt/concurrency.ts";
import { Duration, durationDays, durationInfinity, durationZero, sleep } from "../src/rt/duration.ts";
import { spaced } from "../src/rt/effect/Schedule.ts";
import { type Exit, type Run, Under, asExit, awaitFiber, currentCtx, extend, fork, raise } from "../src/rt/kernel.ts";
import { retry } from "../src/rt/schedule.ts";
import { root } from "./rt-support.ts";

const HOUR = 3_600_000;
const LIMIT_MS = 2_147_483_647;

interface FakeTimers {
  now: number;
  readonly delays: Array<number>;
  readonly overflows: Array<number>;
  activeCount(): number;
  advance(ms: number): void;
}

/** Replaces global `setTimeout`/`clearTimeout` with a deterministic timer that models Node's 32-bit overflow. */
const withFakeTimers = async (run: (timers: FakeTimers) => Promise<void>): Promise<void> => {
  const origSetTimeout = globalThis.setTimeout;
  const origClearTimeout = globalThis.clearTimeout;
  interface Entry {
    readonly id: number;
    readonly at: number;
    readonly fn: () => void;
  }
  let now = 0;
  let nextId = 1;
  const active = new Map<number, Entry>();
  const delays: Array<number> = [];
  const overflows: Array<number> = [];

  const fakeSetTimeout = (fn: () => void, delay = 0): number => {
    const requested = delay;
    delays.push(requested);
    let effective = requested;
    if (requested > LIMIT_MS) {
      overflows.push(requested);
      effective = 1;
    } else if (requested < 0 || Number.isNaN(requested)) {
      effective = 0;
    }
    const id = nextId++;
    active.set(id, { id, at: now + effective, fn });
    return id;
  };

  const fakeClearTimeout = (id: unknown): void => {
    if (typeof id === "number") active.delete(id);
  };

  const timers: FakeTimers = {
    get now() {
      return now;
    },
    delays,
    overflows,
    activeCount: () => active.size,
    advance(ms: number): void {
      const target = now + ms;
      for (;;) {
        let earliest: Entry | undefined;
        for (const entry of active.values()) {
          if (entry.at <= target && (earliest === undefined || entry.at < earliest.at || (entry.at === earliest.at && entry.id < earliest.id))) {
            earliest = entry;
          }
        }
        if (earliest === undefined) break;
        active.delete(earliest.id);
        now = earliest.at;
        earliest.fn();
      }
      now = target;
    },
  };

  Reflect.set(globalThis, "setTimeout", fakeSetTimeout);
  Reflect.set(globalThis, "clearTimeout", fakeClearTimeout);
  try {
    await run(timers);
  } finally {
    Reflect.set(globalThis, "setTimeout", origSetTimeout);
    Reflect.set(globalThis, "clearTimeout", origClearTimeout);
  }
};

const flush = (): Promise<void> =>
  Promise.resolve()
    .then(() => undefined)
    .then(() => undefined)
    .then(() => undefined)
    .then(() => undefined);

/** `task` on `c`. */
const on = (c: TestClock, task: () => unknown): Under => new Under(extend(currentCtx(), CLOCK, c), task);

test("sleepers wake in order, each with what it started run before the clock moves on", async () => {
  const c = new TestClock();
  const log: Array<string> = [];
  const exit = await root(() =>
    on(c, function* (): Run {
      const sleeper = (name: string, hours: number) =>
        fork(function* (): Run {
          yield sleep(new Duration(hours * HOUR));
          log.push(`${name} at ${clock().millis() / HOUR}`);
          // a fiber the wake starts runs before the next sleeper wakes
          fork(() => void log.push(`${name}'s child`), currentCtx());
          return undefined;
        }, currentCtx());
      const fibers = [sleeper("two", 2), sleeper("one", 1), sleeper("also one", 1)];
      yield* c.run((now) => now + HOUR, BigInt(HOUR) * 1_000_000n);
      log.push(`adjusted to ${clock().millis() / HOUR}`);
      yield* c.run(() => 3 * HOUR, undefined);
      for (const f of fibers) yield awaitFiber(f);
      return [clock().nanos(), clock().monotonic()];
    }),
  );
  assert.deepEqual(log, [
    "one at 1",
    "one's child",
    "also one at 1",
    "also one's child",
    "adjusted to 1",
    "two at 2",
    "two's child",
  ]);
  assert.deepEqual(exit.value, [3n * BigInt(HOUR) * 1_000_000n, 3n * BigInt(HOUR) * 1_000_000n]);
});

test("a timeout and a retry wait for virtual time", async () => {
  const c = new TestClock();
  let calls = 0;
  const exit = await root(() =>
    on(c, function* (): Run {
      const timed = fork(() => timeout(5, () => sleep(new Duration(HOUR))), currentCtx());
      const retried = fork(
        () =>
          retry(spaced(new Duration(HOUR)))(() => {
            calls++;
            return calls < 3 ? raise(fail("again")) : "done";
          }),
        currentCtx(),
      );
      yield* c.run((now) => now + HOUR, undefined);
      const atHour = calls;
      yield* c.run((now) => now + HOUR, undefined);
      assert.equal(atHour, 2);
      assert.notEqual(asExit(yield awaitFiber(timed)).cause, undefined, "timed out");
      assert.equal(asExit(yield awaitFiber(retried)).value, "done");
      return undefined;
    }),
  );
  assert.equal(exit.cause, undefined);
});

test("the live clock sleeps in real time", async () => {
  const started = performance.now();
  const before = clock().monotonic();
  await root(() => sleep(new Duration(5)));
  assert.ok(performance.now() - started >= 4);
  assert.ok(clock().monotonic() - before >= 4_000_000n);
  assert.ok(clock().millis() > 1_700_000_000_000);
});

const startSleep = (duration: Duration): { fiber: ReturnType<typeof fork>; exit: () => Exit | undefined } => {
  let done: Exit | undefined;
  const fiber = fork(() => sleep(duration), currentCtx());
  fiber.observe((e) => {
    done = e;
  });
  return { fiber, exit: () => done };
};

test("live clock waits full delay at 32-bit signed max without chunking", async () => {
  assert.equal(MAX_TIMEOUT_MS, LIMIT_MS);
  await withFakeTimers(async (timers) => {
    const { exit } = startSleep(new Duration(LIMIT_MS));
    await flush();
    assert.deepEqual(timers.delays, [LIMIT_MS]);
    assert.deepEqual(timers.overflows, []);
    timers.advance(LIMIT_MS - 1);
    await flush();
    assert.equal(exit(), undefined);
    timers.advance(1);
    await flush();
    assert.equal(exit()?.cause, undefined);
    assert.notEqual(exit(), undefined);
    assert.equal(timers.activeCount(), 0);
  });
});

test("live clock chunks delays at and above the 32-bit signed limit (2^31 ms, 25 days, multi-chunk)", async () => {
  // At overflow boundary: 2^31 ms = LIMIT_MS + 1
  await withFakeTimers(async (timers) => {
    const { exit } = startSleep(new Duration(LIMIT_MS + 1));
    await flush();
    assert.deepEqual(timers.overflows, []);
    assert.deepEqual(timers.delays, [LIMIT_MS]);
    timers.advance(10);
    await flush();
    assert.equal(exit(), undefined, "must not wake after 1 ms overflow");
    timers.advance(LIMIT_MS - 10);
    await flush();
    assert.equal(exit(), undefined, "must wait for final 1 ms interval");
    assert.deepEqual(timers.delays, [LIMIT_MS, 1]);
    timers.advance(1);
    await flush();
    assert.notEqual(exit(), undefined);
    assert.equal(exit()?.cause, undefined);
    assert.equal(timers.activeCount(), 0);
  });

  // 25 days = 2_160_000_000 ms (issue #1209)
  await withFakeTimers(async (timers) => {
    const days25 = durationDays(25);
    assert.equal(days25._tag, "Success");
    if (days25._tag !== "Success") return;
    assert.equal(days25.success.millis, 2_160_000_000);
    const { exit } = startSleep(days25.success);
    await flush();
    assert.deepEqual(timers.overflows, []);
    assert.deepEqual(timers.delays, [LIMIT_MS]);
    timers.advance(10);
    await flush();
    assert.equal(exit(), undefined, "25-day sleep must not resume after ~1 ms");
    timers.advance(LIMIT_MS - 10);
    await flush();
    assert.equal(exit(), undefined);
    const remainder = 2_160_000_000 - LIMIT_MS;
    assert.deepEqual(timers.delays, [LIMIT_MS, remainder]);
    timers.advance(remainder - 1);
    await flush();
    assert.equal(exit(), undefined);
    timers.advance(1);
    await flush();
    assert.notEqual(exit(), undefined);
    assert.equal(exit()?.cause, undefined);
    assert.equal(timers.now, 2_160_000_000);
    assert.equal(timers.activeCount(), 0);
  });

  // Multi-chunk: 60 days = 5_184_000_000 ms (2 full chunks + remainder)
  await withFakeTimers(async (timers) => {
    const days60 = durationDays(60);
    assert.equal(days60._tag, "Success");
    if (days60._tag !== "Success") return;
    const total = days60.success.millis;
    const { exit } = startSleep(days60.success);
    await flush();
    timers.advance(LIMIT_MS);
    await flush();
    assert.equal(exit(), undefined);
    timers.advance(LIMIT_MS);
    await flush();
    assert.equal(exit(), undefined);
    const remainder = total - 2 * LIMIT_MS;
    assert.deepEqual(timers.delays, [LIMIT_MS, LIMIT_MS, remainder]);
    assert.deepEqual(timers.overflows, []);
    timers.advance(remainder - 1);
    await flush();
    assert.equal(exit(), undefined);
    timers.advance(1);
    await flush();
    assert.notEqual(exit(), undefined);
    assert.equal(exit()?.cause, undefined);
    assert.equal(timers.now, total);
    assert.equal(timers.activeCount(), 0);
  });

  // Exact multiple of LIMIT_MS: no spurious trailing 0 ms timer
  await withFakeTimers(async (timers) => {
    const { exit } = startSleep(new Duration(2 * LIMIT_MS));
    await flush();
    timers.advance(LIMIT_MS);
    await flush();
    assert.equal(exit(), undefined);
    assert.deepEqual(timers.delays, [LIMIT_MS, LIMIT_MS]);
    timers.advance(LIMIT_MS);
    await flush();
    assert.notEqual(exit(), undefined);
    assert.equal(exit()?.cause, undefined);
    assert.deepEqual(timers.delays, [LIMIT_MS, LIMIT_MS]);
  });
});

test("live clock preserves cancellation mid-wait across chunks and during the final interval", async () => {
  // Cancel during chunk 1 of a 60-day sleep
  await withFakeTimers(async (timers) => {
    const days60 = durationDays(60);
    if (days60._tag !== "Success") return;
    const { fiber, exit } = startSleep(days60.success);
    await flush();
    timers.advance(1_000_000_000);
    assert.equal(timers.activeCount(), 1);
    fiber.interrupt(1);
    await flush();
    assert.notEqual(exit()?.cause, undefined);
    assert.equal(timers.activeCount(), 0);
    const countAfterCancel = timers.delays.length;
    timers.advance(6_000_000_000);
    await flush();
    assert.equal(timers.delays.length, countAfterCancel);
  });

  // Cancel during intermediate chunk 2 of a 60-day sleep
  await withFakeTimers(async (timers) => {
    const days60 = durationDays(60);
    if (days60._tag !== "Success") return;
    const { fiber, exit } = startSleep(days60.success);
    await flush();
    timers.advance(LIMIT_MS + 100);
    await flush();
    assert.equal(exit(), undefined);
    assert.equal(timers.delays.length, 2);
    assert.equal(timers.activeCount(), 1);
    fiber.interrupt(2);
    await flush();
    assert.notEqual(exit()?.cause, undefined);
    assert.equal(timers.activeCount(), 0);
    timers.advance(6_000_000_000);
    await flush();
    assert.equal(timers.delays.length, 2);
  });

  // Cancel during the final interval of a 25-day sleep
  await withFakeTimers(async (timers) => {
    const days25 = durationDays(25);
    if (days25._tag !== "Success") return;
    const { fiber, exit } = startSleep(days25.success);
    await flush();
    timers.advance(LIMIT_MS);
    await flush();
    assert.equal(exit(), undefined);
    assert.equal(timers.delays.length, 2);
    assert.equal(timers.activeCount(), 1);
    timers.advance(1_000_000);
    fiber.interrupt(3);
    await flush();
    assert.notEqual(exit()?.cause, undefined);
    assert.equal(timers.activeCount(), 0);
    timers.advance(20_000_000);
    await flush();
    assert.equal(timers.delays.length, 2);
  });
});

test("live clock and sleep handle Duration.infinity and non-positive delays", async () => {
  await withFakeTimers(async (timers) => {
    // Duration.infinity never fires until interrupted and schedules no timer
    const { fiber, exit } = startSleep(durationInfinity);
    await flush();
    assert.deepEqual(timers.delays, []);
    assert.equal(timers.activeCount(), 0);
    timers.advance(10_000_000_000);
    await flush();
    assert.equal(exit(), undefined);
    fiber.interrupt(4);
    await flush();
    assert.notEqual(exit()?.cause, undefined);

    // Direct live clock().timer(Infinity, ...) never fires and is cleanly cancellable
    let infFired = false;
    const stopInf = clock().timer(Infinity, () => {
      infFired = true;
    });
    timers.advance(10_000_000_000);
    assert.equal(infFired, false);
    assert.deepEqual(timers.delays, []);
    stopInf();

    // <= 0 ms sleeps yield on the scheduler without scheduling setTimeout
    const zeroExit = await root(() => sleep(durationZero));
    assert.equal(zeroExit.cause, undefined);
    const negExit = await root(() => sleep(new Duration(-5)));
    assert.equal(negExit.cause, undefined);
    assert.deepEqual(timers.delays, []);

    // Direct live clock().timer(<= 0, ...) fires on 0 ms and supports cancellation
    let zeroFired = false;
    const stopCancelled = clock().timer(-10, () => {
      zeroFired = true;
    });
    stopCancelled();
    timers.advance(1);
    assert.equal(zeroFired, false);
    assert.equal(timers.activeCount(), 0);

    let fired = 0;
    clock().timer(0, () => {
      fired++;
    });
    timers.advance(0);
    assert.equal(fired, 1);
    assert.deepEqual(timers.overflows, []);
  });
});

test("real live clock does not overflow a 25-day sleep into a ~1 ms wake", async () => {
  const days25 = durationDays(25);
  assert.equal(days25._tag, "Success");
  if (days25._tag !== "Success") return;
  const warnings: Array<string> = [];
  const onWarning = (warning: Error): void => {
    warnings.push(warning.name);
  };
  process.on("warning", onWarning);
  try {
    const exit = await root(() => timeout(20, () => sleep(days25.success)));
    assert.notEqual(exit.cause, undefined, "20 ms timeout must beat 25-day sleep");
  } finally {
    process.off("warning", onWarning);
  }
  assert.equal(warnings.includes("TimeoutOverflowWarning"), false);
});
