// The bindings of `ExecutionPlan` on the kernel, as Go's `flickrt` has them:
// ordered steps that each provide a layer and optionally retry by attempts,
// schedule, or predicate, reporting AttemptStart / AttemptSuccess / AttemptFailure.
import { tag } from "../../tags.ts";
import { fail, isFail, raise } from "../cause.ts";
import { clock } from "../clock.ts";
import { fromNanos } from "../duration.ts";
import { type Run, Under, asExit, atMask, currentCtx, currentFiber, exitOf, extend, lookup } from "../fiber.ts";
import { caught } from "../fiber_ops.ts";
import { type Layer, layerRun } from "../layer.ts";
import { Failure } from "../outcome.ts";
import { retry, scheduleFromOptions } from "../schedule.ts";
import { type Schedule, recurs } from "./Schedule.ts";

export interface PlanStep {
  readonly provide: Layer;
  readonly attempts: number;
  readonly schedule: Schedule | undefined;
  readonly while: ((input: unknown) => unknown) | undefined;
}

export type ExecutionPlan = ReadonlyArray<PlanStep>;

export interface PlanMetadata {
  readonly attempt: number;
  readonly stepIndex: number;
}

export interface PlanAttempt {
  readonly attempt: number;
  readonly stepAttempt: number;
  readonly stepIndex: number;
}

export const PLAN_METADATA: object = /*#__PURE__*/ Object.freeze({ key: "effect/ExecutionPlan/CurrentMetadata" });
const DEFAULT_PLAN_METADATA: PlanMetadata = /*#__PURE__*/ Object.freeze({ attempt: 0, stepIndex: 0 });

export const ATTEMPT_START = /*#__PURE__*/ tag("ExecutionPlan.Event.AttemptStart");
export const ATTEMPT_SUCCESS = /*#__PURE__*/ tag("ExecutionPlan.Event.AttemptSuccess");
export const ATTEMPT_FAILURE = /*#__PURE__*/ tag("ExecutionPlan.Event.AttemptFailure");

const SCHEDULE_ONCE: Schedule = /*#__PURE__*/ recurs(1);

export const flickStep = (provide: Layer): PlanStep => ({
  provide,
  attempts: 0,
  schedule: undefined,
  while: undefined,
});

export const flickWithAttempts =
  (attempts: number) =>
  (step: PlanStep): PlanStep => ({ ...step, attempts });

export const flickWithSchedule =
  (schedule: Schedule) =>
  (step: PlanStep): PlanStep => ({ ...step, schedule });

export const flickWithWhile =
  (f: (input: unknown) => unknown) =>
  (step: PlanStep): PlanStep => ({ ...step, while: f });

export const flickMake = (steps: ReadonlyArray<PlanStep>): ExecutionPlan => [...steps];

export const flickMerge = (plans: ReadonlyArray<ExecutionPlan>): ExecutionPlan => plans.flat();

export const flickCurrentMetadata = (): PlanMetadata => {
  const found = lookup(PLAN_METADATA);
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- only `PLAN_METADATA` holds `PlanMetadata`
  return found === undefined ? DEFAULT_PLAN_METADATA : (found as PlanMetadata);
};

/** The retry schedule for `step`; `undefined` means a single attempt with no retries. */
export const stepRetries = (step: PlanStep, first: boolean): Schedule | undefined => {
  let times = step.attempts === 0 ? -1 : step.attempts;
  if (!first) {
    const sch = step.schedule === undefined && step.attempts === 0 ? SCHEDULE_ONCE : step.schedule;
    return scheduleFromOptions(sch, step.while, times);
  }
  if (step.attempts === 1 || (step.schedule === undefined && step.attempts === 0)) return undefined;
  if (times > 0) times--;
  return scheduleFromOptions(step.schedule, step.while, times);
};

function* emitEvent(onEvent: (event: unknown) => unknown, event: unknown): Run {
  yield exitOf(() => onEvent(event));
  return undefined;
}

interface PlanState {
  attempt: number;
  lastStepIndex: number;
  stepAttempt: number;
}

function* attemptStep(
  state: PlanState,
  index: number,
  step: PlanStep,
  onEvent: (event: unknown) => unknown,
  task: () => unknown,
): Run {
  state.attempt++;
  const meta: PlanMetadata = { attempt: state.attempt, stepIndex: index };
  const ctx = extend(currentCtx(), PLAN_METADATA, meta);
  const fiber = currentFiber();
  const outer = fiber.mask;
  fiber.mask = outer + 1;
  try {
    if (index !== state.lastStepIndex) {
      state.lastStepIndex = index;
      state.stepAttempt = 0;
    }
    state.stepAttempt++;
    const info: PlanAttempt = { attempt: state.attempt, stepAttempt: state.stepAttempt, stepIndex: index };
    const clk = clock();
    yield emitEvent(onEvent, { _tag: ATTEMPT_START, _0: info });
    const started = clk.monotonic();
    const exit = asExit(
      yield exitOf(() => atMask(outer, () => new Under(ctx, () => layerRun(step.provide, () => task())))),
    );
    const took = fromNanos(clk.monotonic() - started);
    if (exit.cause === undefined) {
      yield emitEvent(onEvent, { _tag: ATTEMPT_SUCCESS, _0: info, _1: took });
      return exit.value;
    }
    yield emitEvent(onEvent, { _tag: ATTEMPT_FAILURE, _0: info, _1: took, _2: new Failure(exit.cause) });
    return raise(exit.cause);
  } finally {
    fiber.mask = outer;
  }
}

function* withExecutionPlanStep(
  plan: ExecutionPlan,
  onEvent: (event: unknown) => unknown,
  task: () => unknown,
): Run {
  const state: PlanState = { attempt: 0, lastStepIndex: -1, stepAttempt: 0 };
  let value: unknown;
  let lastError: unknown;
  let failed = false;
  for (let i = 0; i < plan.length && (i === 0 || failed); i++) {
    const step = plan[i];
    if (step === undefined) break;
    const attemptTask = (): Run => attemptStep(state, i, step, onEvent, task);
    let next: () => unknown = attemptTask;
    if (i > 0) {
      const previous = lastError;
      let attempted = false;
      const wrapped = attemptTask;
      const replay = (): unknown => {
        if (attempted) return wrapped();
        attempted = true;
        return raise(fail(previous));
      };
      const sch = stepRetries(step, false);
      next = sch === undefined ? replay : () => retry(sch)(replay);
    } else {
      const sch = stepRetries(step, true);
      if (sch !== undefined) next = () => retry(sch)(attemptTask);
    }
    const exit = asExit(yield caught(next));
    if (exit.cause === undefined) {
      value = exit.value;
      failed = false;
    } else {
      const r = exit.cause.reasons.find(isFail);
      if (r === undefined) return raise(exit.cause);
      lastError = r.error;
      failed = true;
    }
  }
  if (failed) return raise(fail(lastError));
  return value;
}

export const flickWithExecutionPlan =
  (plan: ExecutionPlan) =>
  (onEvent: (event: unknown) => unknown) =>
  (task: () => unknown): Run =>
    withExecutionPlanStep(plan, onEvent, task);
