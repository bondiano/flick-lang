// Non-startup fiber combinators and test-clock scheduling tracker.
// Kept out of `fiber.ts` so CLI startup loads no extra ESM module.
import { causeOf, failed, interrupt, raise, succeeded } from "./cause.ts";
import { Instruction, type Run, currentFiber, fiberHooks, inNativeFiber, isRun } from "./fiber.ts";
import { skipHandler } from "./handle.ts";

/** Fails at once when the current fiber has a pending unmasked interruption. */
export const checkInterrupt = (): void => {
  if (!inNativeFiber()) return;
  const fiber = currentFiber();
  if (fiber._q !== 0 && fiber.mask === 0) raise(interrupt(fiber._q));
};

/** The tasks a wake by a test clock scheduled, theirs included, not yet run; `idle` runs when none is left. */
export class Tracker {
  pending = 0;
  declare idle: (() => void) | undefined;
}

let tracker: Tracker | undefined;

const wrapScheduled = (task: () => void): (() => void) => {
  const t = tracker;
  if (t === undefined) return task;
  t.pending++;
  return () => {
    try {
      tracked(t, task);
    } finally {
      if (--t.pending === 0) t.idle?.();
    }
  };
};

/** Runs `f`, counting in `t` what it schedules. */
export const tracked = (t: Tracker, f: () => void): void => {
  const saved = tracker;
  const savedHook = fiberHooks.schedule;
  tracker = t;
  fiberHooks.schedule = wrapScheduled;
  try {
    f();
  } finally {
    tracker = saved;
    fiberHooks.schedule = savedHook;
  }
};

/** `task` under a recovery: how it ended, unless an interruption skips it. */
export function* caught(task: () => unknown): Run {
  try {
    return succeeded(yield task());
  } catch (thrown) {
    const cause = causeOf(thrown);
    skipHandler(currentFiber(), cause);
    return failed(cause);
  }
}

function* then(call: unknown, f: (value: unknown) => unknown): Run {
  return f(yield call);
}

/** `f` of what `call` gives: at once when it is a value. */
export const mapped = (call: unknown, f: (value: unknown) => unknown): unknown =>
  isRun(call) || call instanceof Instruction ? then(call, f) : f(call);
