// Running tasks by a schedule: repeat, retry and scheduleFrom, as Go's
// `flickrt` has them. Each step of the schedule reads the clock, and the delay
// it chooses is a wait.
import { type Option, none, some } from "../core/data.ts";
import { type Cause, type Fail, fail, isFail, raise, unwinds } from "./cause.ts";
import { clock } from "./clock.ts";
import { sleep } from "./duration.ts";
import { type Run, Under, asExit, currentCtx, extend } from "./fiber.ts";
import { caught } from "./fiber_ops.ts";
import {
  DEFAULT_METADATA,
  METADATA,
  type Metadata,
  type Schedule,
  counter,
  forever,
  outOf,
  passthrough,
  while as whileSchedule,
} from "./effect/Schedule.ts";

/** A step of a run of a schedule: its metadata, or with `done` the last output. */
export class Stepped {
  readonly meta: Metadata;
  readonly done: boolean;
  constructor(meta: Metadata, done: boolean) {
    this.meta = meta;
    this.done = done;
  }
}

export const steppedOf = (value: unknown): Stepped => {
  if (value instanceof Stepped) return value;
  throw new TypeError("not a step of a schedule");
};

function* stepSchedule(
  step: (now: number, input: unknown) => unknown,
  count: (now: number, input: unknown) => Omit<Metadata, "output" | "duration">,
  input: unknown,
): Run {
  const now = clock().millis();
  const [output, delay, done] = outOf(yield step(now, input));
  if (done) return new Stepped({ ...DEFAULT_METADATA, output }, true);
  const m: Metadata = { ...count(now, input), output, duration: delay };
  yield sleep(delay);
  return new Stepped(m, false);
}

/** A run that reads the clock for each input and waits the step's delay. */
export const stepper = (s: Schedule): ((input: unknown) => Run) => {
  const step = s.start();
  const count = counter();
  return (input) => stepSchedule(step, count, input);
};

/** `task` with `m` as the metadata `Schedule.current_metadata` reads. */
export const withMetadata = (m: Metadata, task: () => unknown): Under => new Under(extend(currentCtx(), METADATA, m), task);

/** The first error of a cause that holds only typed errors. */
export const errorOnly = (cause: Cause): Fail | undefined => {
  if (cause.reasons.length === 0 || unwinds(cause) || !cause.reasons.every(isFail)) return undefined;
  return cause.reasons.find(isFail);
};

const PASSTHROUGH_FOREVER: Schedule = /*#__PURE__*/ passthrough(forever);

/** Builds a retry schedule from optional schedule, predicate, and attempt cap (`-1` for unbounded). */
export const scheduleFromOptions = (
  schedule: Schedule | undefined,
  whileFn: ((input: unknown) => unknown) | undefined,
  times: number,
): Schedule => {
  let s: Schedule = schedule === undefined ? PASSTHROUGH_FOREVER : passthrough(schedule);
  if (whileFn !== undefined) s = whileSchedule((m: Metadata) => whileFn(m.input))(s);
  if (times >= 0) s = whileSchedule((m: Metadata) => m.attempt <= times)(s);
  return s;
};

function* repeatLoop(
  step: (input: unknown) => Run,
  task: () => unknown,
  state: { meta: Metadata },
): Run {
  for (;;) {
    const value: unknown = yield withMetadata(state.meta, task);
    const { meta: m, done } = steppedOf(yield step(value));
    if (done) return m.output;
    state.meta = m;
  }
}

/**
 * Runs `task` again while the schedule, given each result, goes on: the
 * schedule's last output. A typed failure goes to `orElse`, with the metadata
 * of the last step if one ran.
 */
function* repeating(s: Schedule, orElse: (error: unknown, last: Option<Metadata>) => unknown, task: () => unknown): Run {
  const step = stepper(s);
  const state = { meta: DEFAULT_METADATA };
  const exit = asExit(yield caught(() => repeatLoop(step, task, state)));
  if (exit.cause === undefined) return exit.value;
  const error = errorOnly(exit.cause);
  if (error === undefined) return raise(exit.cause);
  return orElse(error.error, state.meta.attempt === 0 ? none : some(state.meta));
}

/** Runs `task` again after each typed failure while the schedule, given the error, goes on; then `orElse` of the last error and the output. */
function* retrying(s: Schedule, orElse: (error: unknown, output: unknown) => unknown, task: () => unknown): Run {
  const step = stepper(s);
  let meta = DEFAULT_METADATA;
  for (;;) {
    const exit = asExit(yield caught(() => withMetadata(meta, task)));
    if (exit.cause === undefined) return exit.value;
    const error = errorOnly(exit.cause);
    if (error === undefined) return raise(exit.cause);
    const { meta: m, done } = steppedOf(yield step(error.error));
    if (done) return orElse(error.error, m.output);
    meta = m;
  }
}

/** Steps the schedule with `initial`, then runs `task` and steps it with each result until it ends: its last output. */
function* scheduledFrom(s: Schedule, initial: unknown, task: () => unknown): Run {
  const step = stepper(s);
  let stepped = steppedOf(yield step(initial));
  while (!stepped.done) stepped = steppedOf(yield step(yield withMetadata(stepped.meta, task)));
  return stepped.meta.output;
}

const failWith = (error: unknown): never => raise(fail(error));

export const retry =
  (s: Schedule) =>
  (task: () => unknown): Run =>
    retrying(s, failWith, task);

export const retryOrElse =
  (s: Schedule, orElse: (error: unknown, output: unknown) => unknown) =>
  (task: () => unknown): Run =>
    retrying(s, orElse, task);

export const repeat =
  (s: Schedule) =>
  (task: () => unknown): Run =>
    repeating(s, failWith, task);

export const repeatOrElse =
  (s: Schedule, orElse: (error: unknown, last: Option<Metadata>) => unknown) =>
  (task: () => unknown): Run =>
    repeating(s, orElse, task);

const scheduleIt =
  (s: Schedule) =>
  (task: () => unknown): Run =>
    scheduledFrom(s, undefined, task);
export { scheduleIt as schedule };

export const scheduleFrom =
  (initial: unknown, s: Schedule) =>
  (task: () => unknown): Run =>
    scheduledFrom(s, initial, task);
