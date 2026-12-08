// The clock fibers read and sleep by: the host's, or the virtual one of a test
// in the evidence, which moves only when the test moves it (the test clock, as
// Go's `flickrt` has it).
import { type Run, Suspend, awaitFiber, currentCtx, fork, lookup, yieldNow } from "./fiber.ts";
import { Tracker, tracked } from "./fiber_ops.ts";
import { writeStderr } from "./host.ts";
import { hostClockHooks } from "./runner/host.ts";

export interface Clock {
  /** Milliseconds since 1970-01-01 UTC. */
  millis(): number;
  /** Nanoseconds since 1970-01-01 UTC. */
  nanos(): bigint;
  /** Nanoseconds that never go back. */
  monotonic(): bigint;
  /** Calls `wake` in `millis`, finite and positive; what stops the wait. */
  timer(millis: number, wake: () => void): () => void;
}

/** Maximum delay accepted by `setTimeout` without 32-bit signed integer overflow (`2^31 - 1` ms). */
export const MAX_TIMEOUT_MS = 2_147_483_647;

/** Converts milliseconds to integer nanoseconds. */
export const toNanos = (ms: number): bigint => BigInt(Math.round(ms * 1e6));

const live: Clock = {
  millis: () => Date.now(),
  nanos: () => toNanos(performance.timeOrigin + performance.now()),
  monotonic: () => toNanos(performance.now()),
  timer: (millis, done) => {
    if (!(millis < Infinity)) return () => {};
    let id: ReturnType<typeof setTimeout>;
    const arm = (left: number): void => {
      id = left > MAX_TIMEOUT_MS
        ? setTimeout(() => arm(left - MAX_TIMEOUT_MS), MAX_TIMEOUT_MS)
        : setTimeout(done, left);
    };
    arm(millis > 0 ? millis : 0);
    return () => clearTimeout(id);
  },
};

/** The key of the clock in the evidence. */
export const CLOCK: object = /*#__PURE__*/ Object.freeze({ key: "effect/Clock" });

/** Whether `found` is a clock; only a test puts one in the evidence. */
const isClock = (found: unknown): found is Clock =>
  typeof found === "object" && found !== null && typeof Reflect.get(found, "timer") === "function";

/** The custom clock installed in evidence, or `undefined` when using the live host clock. */
export const installedClock = (): Clock | undefined => {
  const found = lookup(CLOCK);
  return isClock(found) ? found : undefined;
};

hostClockHooks.millis = (): number => installedClock()?.millis() ?? Date.now();
hostClockHooks.nanos = (): bigint => installedClock()?.nanos() ?? toNanos(performance.timeOrigin + performance.now());
hostClockHooks.monotonic = (): bigint => installedClock()?.monotonic() ?? toNanos(performance.now());

/** The clock of what runs now. It does not name `TestClock`, so a bundle that runs no test drops it. */
export const clock = (): Clock => installedClock() ?? live;

const BUSY =
  "A fiber woken by the test clock is still running without suspending, so the test clock stopped waiting for it. " +
  "Sleeps it starts later may be scheduled relative to a later time.";

interface Sleeper {
  readonly at: number;
  readonly wake: () => void;
}

const millisToNanos = (millis: number): bigint => {
  const whole = Math.floor(millis);
  return BigInt(whole) * 1_000_000n + BigInt(Math.floor((millis - whole) * 1e6));
};

/** Wakes a sleeper and waits until what the wake scheduled has run, or a second of real time. */
function* wake(sleeper: Sleeper): Run {
  const t = new Tracker();
  tracked(t, sleeper.wake);
  if (t.pending > 0) {
    yield new Suspend((resolve) => {
      const timer = setTimeout(() => {
        t.idle = undefined;
        writeStderr(`warning: ${BUSY}\n`);
        resolve(undefined);
      }, 1000);
      t.idle = () => {
        clearTimeout(timer);
        resolve(undefined);
      };
      return () => {
        clearTimeout(timer);
        t.idle = undefined;
      };
    });
  }
  return yieldNow();
}

/** Virtual time from 0: `adjust` and `setTime` move it, waking the sleepers due on the way, in order. */
export class TestClock implements Clock {
  private now = 0;
  private wall = 0n;
  private mono = 0n;
  /** By descending time: the next to wake is last. */
  private readonly sleeps: Array<Sleeper> = [];
  /** The fibers waiting for the adjustment that runs now to end. */
  private queue: Array<() => void> | undefined = undefined;

  millis(): number {
    return this.now;
  }
  nanos(): bigint {
    return this.wall;
  }
  monotonic(): bigint {
    return this.mono;
  }

  timer(millis: number, wakeUp: () => void): () => void {
    const sleeper: Sleeper = { at: this.now + millis, wake: wakeUp };
    // before the sleepers of the same time, so that those wake in the order they came
    let low = 0;
    let high = this.sleeps.length;
    while (low < high) {
      const mid = (low + high) >>> 1;
      if ((this.sleeps[mid]?.at ?? 0) > sleeper.at) low = mid + 1;
      else high = mid;
    }
    this.sleeps.splice(low, 0, sleeper);
    return () => {
      const i = this.sleeps.indexOf(sleeper);
      if (i >= 0) this.sleeps.splice(i, 1);
    };
  }

  private advanceTo(at: number): void {
    const delta = at - this.now;
    if (delta > 0 && Number.isFinite(delta)) this.mono += BigInt(Math.round(delta * 1e6));
    if (Number.isFinite(at)) this.wall = millisToNanos(at);
    this.now = at;
  }

  /** Moves the clock to `step` of its time, one adjustment at a time; `nanos` is an adjustment's exact length. */
  *run(step: (now: number) => number, nanos: bigint | undefined): Run {
    while (this.queue !== undefined) {
      const queue = this.queue;
      yield new Suspend((resolve) => {
        const go = (): void => resolve(undefined);
        queue.push(go);
        return () => {
          const i = queue.indexOf(go);
          if (i >= 0) queue.splice(i, 1);
        };
      });
    }
    const queue: Array<() => void> = [];
    this.queue = queue;
    try {
      // the fibers started before the adjustment register their sleeps first
      yield awaitFiber(fork(yieldNow, currentCtx()));
      const [wall, mono] = [this.wall, this.mono];
      const end = step(this.now);
      for (let next = this.sleeps.at(-1); next !== undefined && next.at <= end; next = this.sleeps.at(-1)) {
        this.sleeps.pop();
        this.advanceTo(next.at);
        yield wake(next);
      }
      this.advanceTo(end);
      if (nanos !== undefined && Number.isFinite(end)) {
        this.wall = wall + nanos;
        if (nanos > 0n) this.mono = mono + nanos;
      }
    } finally {
      this.queue = undefined;
      // the first of them to run takes the next turn, and the others wait for it
      for (const go of queue) go();
    }
    return undefined;
  }
}

/** The test clock of what runs now. */
export const currentTestClock = (): TestClock => {
  const found = lookup(CLOCK);
  if (found instanceof TestClock) return found;
  throw new Error("a test moves only the clock of its own `Test.clock_test`");
};
