// The bindings of `Effect` on the kernel: what the runtime contract's cases run.
import { none, some, type Data } from "../../core/data.ts";
import { clock } from "../clock.ts";
import { allOf } from "../concurrency.ts";
import { Duration, sleep } from "../duration.ts";
import { type Exit, cleanExit, die as dieCause, failed, hasInterrupts, hasRealDie, interrupt, isDie, isInterrupt, raise, stripSignals, succeeded } from "../cause.ts";
import { describeDefect } from "../describe.ts";
import {
  type Run,
  Suspend,
  asExit,
  atMask,
  currentFiber,
  exitOf,
  raiseOf,
  uninterruptible as masked,
  yieldNow,
} from "../fiber.ts";
import { caught } from "../fiber_ops.ts";
import { Failure, RawCause } from "../outcome.ts";
import { addFinalizerExit, finalize } from "../owner.ts";
import { cleanupAfter } from "../handle.ts";

export { sleep };

/** `Effect.void`. */
const nothing = (): undefined => undefined;
export { nothing as void };

function* zipStep(self: () => unknown, that: () => unknown): Run {
  const first = yield self();
  const second = yield that();
  return [first, second];
}

function* zipWithStep(
  self: () => unknown,
  that: () => unknown,
  combine: (first: unknown, second: unknown) => unknown,
): Run {
  const first = yield self();
  const second = yield that();
  return combine(first, second);
}

/** Run two task values in order and keep both results. */
export const zip =
  (that: () => unknown) =>
  (self: () => unknown): Run =>
    zipStep(self, that);

export const zipWith =
  (that: () => unknown, combine: (first: unknown, second: unknown) => unknown) =>
  (self: () => unknown): Run =>
    zipWithStep(self, that, combine);

/** The elapsed monotonic time and the result, including under a test clock. */
export function* timed(task: () => unknown): Run {
  const started = clock().monotonic();
  const value = yield task();
  const nanos = clock().monotonic() - started;
  return [new Duration(Number(nanos) / 1_000_000, nanos), value];
}

export const die = (message: string): never => raise(dieCause(message));
/** `Effect.fail_cause_sync`: fails with the whole cause of the failure `f ()` gives. */
export const flickFailCauseSync = (f: (unit: undefined) => Failure): never => raise(f(undefined).cause);
export const flickNever = (): Suspend => new Suspend(() => undefined);
export const flickYieldNow = (): unknown => yieldNow();
export const flickFiberId = (): number => currentFiber().id;
export const flickInterrupt = (): never => raise(interrupt(currentFiber().id));

/** Register a scope finalizer with the native owner. */
export const flickAddFinalizer = (finalizer: (cause: unknown) => unknown): unknown =>
  addFinalizerExit((exit: Exit) =>
    finalizer(exit.cause === undefined ? none : some(new RawCause(hasRealDie(exit.cause) ? stripSignals(exit.cause) : exit.cause))),
  );

/** How `task` ended, as a value, unless it unwinds to a handler of effects. */
export function* flickExit(task: () => unknown): Run {
  return cleanExit(asExit(yield caught(task)));
}

function* catchDefectStep(f: (defect: string) => unknown, task: () => unknown): Run {
  const exit = cleanExit(asExit(yield caught(task)));
  if (exit.cause === undefined) return exit.value;
  const defect = exit.cause.reasons.find(isDie);
  return defect === undefined ? raiseOf(exit) : f(describeDefect(defect.defect));
}

/** Recover a defect as inert text; typed failures and unwinding pass through. */
export const flickCatchDefect =
  (f: (defect: string) => unknown) =>
  (task: () => unknown): Run =>
    catchDefectStep(f, task);

export const uninterruptible = (task: () => unknown): Run => masked(task);
export const interruptible = (task: () => unknown): Run => atMask(0, task);

/** `f restore`, one mask deeper; `restore` gives a task the depth around the call. */
export const uninterruptibleMask = (f: (restore: (task: () => unknown) => () => unknown) => unknown): Run => {
  const depth = currentFiber().mask;
  return masked(() => f((task) => () => atMask(depth, task)));
};

export const interruptibleMask = (f: (restore: (task: () => unknown) => () => unknown) => unknown): Run => {
  const depth = currentFiber().mask;
  return atMask(0, () => f((task) => () => atMask(depth, task)));
};

/** `finalizer` runs, masked, however `task` ended; the failures of both join. */
function* finally_(task: () => unknown, finalizer: (exit: Exit) => unknown): Run {
  const fiber = currentFiber();
  const depth = fiber.mask;
  fiber.mask = depth + 1;
  try {
    let exit = asExit(yield exitOf(() => atMask(depth, task)));
    if (exit.cause !== undefined && hasRealDie(exit.cause)) {
      const cleaned = stripSignals(exit.cause);
      if (cleaned !== exit.cause) exit = failed(cleaned);
    }
    const ended = asExit(yield cleanupAfter(exit, () => finalizer(exit)));
    return raiseOf(finalize(exit, ended));
  } finally {
    fiber.mask = depth;
  }
}

export const ensuring =
  (finalizer: () => unknown) =>
  (task: () => unknown): Run =>
    finally_(task, () => finalizer());

export const flickOnExit =
  (f: (exit: Exit) => unknown) =>
  (task: () => unknown): Run =>
    finally_(task, f);

export const flickOnInterrupt =
  (f: (interruptors: ReadonlyArray<number>) => unknown) =>
  (task: () => unknown): Run =>
    finally_(task, (exit) =>
      exit.cause !== undefined && hasInterrupts(exit.cause)
        ? f(exit.cause.reasons.flatMap((r) => (isInterrupt(r) && r.fiberId !== undefined ? [r.fiberId] : [])))
        : undefined,
    );

function* matchCauseStep(
  onFailure: (failure: Failure) => unknown,
  onSuccess: (value: unknown) => unknown,
  task: () => unknown,
): Run {
  const exit = cleanExit(asExit(yield caught(task)));
  return exit.cause === undefined ? onSuccess(exit.value) : onFailure(new Failure(exit.cause));
}

export const flickMatchCause =
  (onFailure: (failure: Failure) => unknown, onSuccess: (value: unknown) => unknown) =>
  (task: () => unknown): Run =>
    matchCauseStep(onFailure, onSuccess, task);

const limitOf = (c: Data): number => {
  const name = c._tag;
  if (name.includes("Sequential")) return 1;
  if (name.includes("Unbounded")) return Infinity;
  const n: unknown = c["_0"];
  return typeof n === "number" ? n : Infinity;
};

export const flickAll =
  (c: Data) =>
  (tasks: ReadonlyArray<() => unknown>): Run =>
    allOf(tasks, limitOf(c));

export const flickSucceedExit = succeeded;

export { repeat, repeatOrElse, retry, retryOrElse, schedule, scheduleFrom } from "../schedule.ts";
export { flickWithExecutionPlan } from "./ExecutionPlan.ts";
