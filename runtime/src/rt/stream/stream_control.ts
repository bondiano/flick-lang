// Stream error handling, lifecycle hooks, services/spans, repetition/scheduling,
// interruption/timeouts, and ExecutionPlan integration.
import type { Result } from "../../core/data.ts";
import { type Cause, type Exit, die, fromReasons, isDie, raise } from "../cause.ts";
import { clock } from "../clock.ts";
import { type Duration, durationHooks, fromMillis, fromNanos, sleep } from "../duration.ts";
import { type Run, exitOf, yieldNow } from "../fiber.ts";
import type { Layer } from "../layer.ts";
import { Failure } from "../outcome.ts";
import {
  ATTEMPT_FAILURE,
  ATTEMPT_START,
  ATTEMPT_SUCCESS,
  type ExecutionPlan,
  PLAN_METADATA,
  type PlanAttempt,
  type PlanMetadata,
  stepRetries,
} from "../effect/ExecutionPlan.ts";
import { Latch, await as latchAwait, close as latchClose, open as latchOpen } from "../effect/Latch.ts";
import { DEFAULT_METADATA, METADATA, type Schedule } from "../effect/Schedule.ts";
import { DEFAULT_SPAN_OPTIONS } from "../effect/Tracer.ts";
import { steppedOf, stepper } from "../schedule.ts";
import {
  Done,
  type Pull,
  RtStream,
  asChunk,
  fromPull,
  fromTransform,
  isStep,
  streamOf,
  transformPull,
} from "./pull.ts";
import {
  channelFlattenArray,
  channelMap,
  channelOrElseIfEmpty,
  channelRepeatLoop,
  channelUnwrap,
} from "./channel_core.ts";
import {
  channelCatchCause,
  channelCatchError,
  channelOnEnd,
  channelOnExit,
  channelOnFirst,
  channelOnStart,
  channelProvideLayer,
  channelProvideServiceEffect,
  channelRepeat,
  channelRetry,
  channelSchedule,
  channelTapCause,
  channelTapError,
  channelUpdateService,
  channelWithSpan,
  ensuring as channelEnsuring,
  flickOnError as channelOnError,
  flickOnExit as channelFlickOnExit,
  ignore as channelIgnore,
  ignoreCause as channelIgnoreCause,
} from "./channel_control.ts";
import { channelHaltWhen, channelInterruptWhen, channelMerge } from "./channel_merge.ts";
import {
  chunkStream,
  onChannel,
  streamEmpty,
  streamFail,
  streamFailCause,
  streamSuspend,
} from "./stream_core.ts";

// ---------------------------------------------------------------------------
// Errors, Lifecycle, Services, and Spans
// ---------------------------------------------------------------------------

const findDefectCause = (c: Cause): Cause | undefined => {
  const d = c.reasons.find(isDie);
  return d === undefined ? undefined : fromReasons([d]);
};

export const streamCatchError = (self: RtStream, f: (err: unknown) => RtStream): RtStream =>
  new RtStream(channelCatchError(self.ch, (e) => f(e).ch));

export const streamCatchCause = (self: RtStream, f: (c: Cause) => RtStream): RtStream =>
  new RtStream(channelCatchCause(self.ch, (c) => f(c).ch));

const catchStream =
  (f: (err: unknown) => RtStream) =>
  (self: RtStream): RtStream =>
    streamCatchError(streamOf(self), f);
export { catchStream as catch };

export const catchIf =
  (p: (err: unknown) => boolean, f: (err: unknown) => RtStream) =>
  (self: RtStream): RtStream =>
    streamCatchError(streamOf(self), (e) => (p(e) ? f(e) : streamFail(e)));

export const catchFilter =
  (filterFn: (err: unknown) => Result<unknown, unknown>, f: (b: unknown) => RtStream) =>
  (self: RtStream): RtStream =>
    streamCatchError(streamOf(self), (e) => {
      const r = filterFn(e);
      return r._tag === "Success" ? f(r.success) : streamFail(r.failure);
    });

export const flickCatchCause =
  (f: (failure: Failure) => RtStream) =>
  (self: RtStream): RtStream =>
    streamCatchCause(streamOf(self), (c) => f(new Failure(c)));

export const flickCatchCauseIf =
  (p: (failure: Failure) => boolean, f: (failure: Failure) => RtStream) =>
  (self: RtStream): RtStream =>
    streamCatchCause(streamOf(self), (c) => {
      const failure = new Failure(c);
      return p(failure) ? f(failure) : streamFailCause(c);
    });

export const flickCatchCauseFilter =
  (
    filterFn: (failure: Failure) => Result<unknown, Failure>,
    f: (b: unknown, failure: Failure) => RtStream,
  ) =>
  (self: RtStream): RtStream =>
    streamCatchCause(streamOf(self), (c) => {
      const failure = new Failure(c);
      const r = filterFn(failure);
      return r._tag === "Success" ? f(r.success, failure) : streamFailCause(r.failure.cause);
    });

export const flickCatchDefect =
  (f: (failure: Failure) => RtStream) =>
  (self: RtStream): RtStream =>
    streamCatchCause(streamOf(self), (c) => {
      const d = findDefectCause(c);
      return d === undefined ? streamFailCause(c) : f(new Failure(d));
    });

export const tapError =
  (f: (err: unknown) => unknown) =>
  (self: RtStream): RtStream =>
    onChannel(self, (c) => channelTapError(c, f));

export const flickTapCause =
  (f: (failure: Failure) => unknown) =>
  (self: RtStream): RtStream =>
    onChannel(self, (c) => channelTapCause(c, (cause) => f(new Failure(cause))));

export const flickTapDefect =
  (f: (failure: Failure) => unknown) =>
  (self: RtStream): RtStream =>
    onChannel(self, (c) =>
      channelTapCause(c, (cause) => {
        const d = findDefectCause(cause);
        return d === undefined ? undefined : f(new Failure(d));
      }),
    );

export const flickOrElseIfEmpty =
  (fallback: RtStream) =>
  (self: RtStream): RtStream =>
    onChannel(self, (c) => channelOrElseIfEmpty(c, () => streamOf(fallback).ch));

export const orElseSucceed =
  (f: (err: unknown) => unknown) =>
  (self: RtStream): RtStream =>
    streamCatchError(streamOf(self), (e) => chunkStream([f(e)]));

export const orDie = (self: RtStream): RtStream =>
  streamCatchError(streamOf(self), (e) => streamFailCause(die(e)));

export const ignore = (self: RtStream): RtStream => onChannel(self, channelIgnore);
export const ignoreCause = (self: RtStream): RtStream => onChannel(self, channelIgnoreCause);

export const retry =
  (s: Schedule) =>
  (self: RtStream): RtStream =>
    onChannel(self, (c) => channelRetry(c, s, true));

export const flickOnExit =
  (f: (exit: Exit) => unknown) =>
  (self: RtStream): RtStream =>
    onChannel(self, channelFlickOnExit(f));

export const flickOnError =
  (f: (failure: Failure) => unknown) =>
  (self: RtStream): RtStream =>
    onChannel(self, channelOnError(f));

export const onStart =
  (task: () => unknown) =>
  (self: RtStream): RtStream =>
    onChannel(self, (c) => channelOnStart(c, task));

export const onFirst =
  (f: (a: unknown) => unknown) =>
  (self: RtStream): RtStream =>
    onChannel(self, (c) => channelOnFirst(c, (chunk) => f(asChunk(chunk)[0])));

export const onEnd =
  (task: () => unknown) =>
  (self: RtStream): RtStream =>
    onChannel(self, (c) => channelOnEnd(c, task));

export const ensuring =
  (task: () => unknown) =>
  (self: RtStream): RtStream =>
    onChannel(self, channelEnsuring(task));

export const provide =
  (layer: Layer) =>
  (self: RtStream): RtStream =>
    onChannel(self, (c) => channelProvideLayer(c, layer));

export const updateService =
  (tag: object, f: (impl: unknown) => unknown) =>
  (self: RtStream): RtStream =>
    onChannel(self, (c) => channelUpdateService(c, tag, f));

export const withSpan =
  (name: string) =>
  (self: RtStream): RtStream =>
    onChannel(self, (c) => channelWithSpan(c, name, DEFAULT_SPAN_OPTIONS));

// ---------------------------------------------------------------------------
// Repeating, Scheduling, Interruption, and Timeouts
// ---------------------------------------------------------------------------

export const repeat =
  (s: Schedule) =>
  (self: RtStream): RtStream =>
    onChannel(self, (c) => channelRepeat(c, s));

function* repeatElementsPull(
  pullElement: Pull,
  s: Schedule,
  st: {
    hasCurrent: boolean;
    element: unknown;
    chunk: ReadonlyArray<unknown>;
    step: ((input: unknown) => Run) | undefined;
  },
): Run {
  for (;;) {
    if (st.hasCurrent && st.step !== undefined) {
      const stepped = steppedOf(yield st.step(st.element));
      if (!stepped.done) return st.chunk;
      st.hasCurrent = false;
      st.step = undefined;
    }
    const raw = pullElement();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return item;
    st.element = item;
    st.chunk = [item];
    st.step = stepper(s);
    st.hasCurrent = true;
    return st.chunk;
  }
}

export const repeatElements =
  (s: Schedule) =>
  (self: RtStream): RtStream =>
    new RtStream(
      fromTransform((upstream, scope) => {
        const pullElement = channelFlattenArray(streamOf(self).ch).transform(upstream, scope);
        const st = {
          hasCurrent: false,
          element: undefined as unknown,
          chunk: [] as ReadonlyArray<unknown>,
          step: undefined as ((input: unknown) => Run) | undefined,
        };
        return () => repeatElementsPull(pullElement, s, st);
      }),
    );

export const forever = (self: RtStream): RtStream =>
  onChannel(self, (c) => channelRepeatLoop(c, () => undefined));

export const schedule =
  (s: Schedule) =>
  (self: RtStream): RtStream => {
    const scheduled = channelSchedule(channelFlattenArray(streamOf(self).ch), s);
    return new RtStream(channelMap(scheduled, (a) => [a]));
  };

export const interruptWhen =
  (task: () => unknown) =>
  (self: RtStream): RtStream =>
    onChannel(self, (c) => channelInterruptWhen(c, task));

export const haltWhen =
  (task: () => unknown) =>
  (self: RtStream): RtStream =>
    onChannel(self, (c) => channelHaltWhen(c, task));

// Timeout & TimeoutOrElse
const TIMED_OUT: object = /*#__PURE__*/ Object.freeze({ kind: "stream/timeout" });

function* timeoutLeftPull(
  pull: Pull,
  ms: number,
  latch: Latch,
  st: { deadline: number; pulling: boolean },
): Run {
  const clk = clock();
  st.deadline = clk.millis() + ms;
  st.pulling = true;
  latchOpen(latch);
  try {
    const raw = pull();
    return isStep(raw) ? yield raw : raw;
  } finally {
    latchClose(latch);
    st.pulling = false;
  }
}

function* timeoutWatcher(
  latch: Latch,
  st: { deadline: number; pulling: boolean },
): Run {
  const clk = clock();
  for (;;) {
    yield latchAwait(latch);
    if (!st.pulling) continue;
    const wait = st.deadline - clk.millis();
    if (wait > 0) yield sleep(fromMillis(wait));
    if (!st.pulling || st.deadline - clk.millis() > 0) continue;
    return raise(die(TIMED_OUT));
  }
}

const streamTimeoutOrElse = (self: RtStream, d: Duration, orElse: () => RtStream): RtStream => {
  const ms = durationHooks.millis(d);
  if (ms === Infinity) return self;
  if (ms <= 0) return streamSuspend(orElse);
  const timed = streamSuspend(() => {
    const st = { deadline: 0, pulling: false };
    const latch = new Latch(false);
    const left = transformPull(self.ch, (pull) => () => timeoutLeftPull(pull, ms, latch, st));
    const right = fromPull(() => () => timeoutWatcher(latch, st));
    return new RtStream(channelMerge(left, right, "left"));
  });
  return streamCatchCause(timed, (c) =>
    c.reasons.some((r) => isDie(r) && r.defect === TIMED_OUT) ? orElse() : streamFailCause(c),
  );
};

export const timeout =
  (d: Duration) =>
  (self: RtStream): RtStream =>
    streamTimeoutOrElse(streamOf(self), d, () => streamEmpty);

export const flickTimeoutOrElse =
  (d: Duration, fallback: RtStream) =>
  (self: RtStream): RtStream =>
    streamTimeoutOrElse(streamOf(self), d, () => streamOf(fallback));

// ---------------------------------------------------------------------------
// ExecutionPlan on Stream
// ---------------------------------------------------------------------------

function* emitPlanEvent(onEvent: (e: unknown) => unknown, event: unknown): Run {
  yield exitOf(() => onEvent(event));
  return undefined;
}

function* retryNoResetStep(
  step: (input: unknown) => Run,
  errVal: unknown,
  metaRef: { meta: unknown },
  loop: () => RtStream,
): Run {
  const stepped = steppedOf(yield step(errVal));
  if (stepped.done) return streamFail(errVal).ch;
  metaRef.meta = stepped.meta;
  yield yieldNow();
  return loop().ch;
}

const streamRetryWithoutReset = (self: RtStream, s: Schedule): RtStream =>
  new RtStream(
    channelUnwrap(() => {
      const step = stepper(s);
      const metaRef = { meta: DEFAULT_METADATA as unknown };
      const loop = (): RtStream => {
        const withMeta = new RtStream(
          channelProvideServiceEffect(self.ch, METADATA, () => metaRef.meta),
        );
        return streamCatchError(withMeta, (errVal) =>
          new RtStream(channelUnwrap(() => retryNoResetStep(step, errVal, metaRef, loop))),
        );
      };
      return loop().ch;
    }),
  );

export const flickStreamWithExecutionPlan =
  (plan: ExecutionPlan, preventFallback: boolean, onEvent: (event: unknown) => unknown) =>
  (self: RtStream): RtStream => {
    const src = streamOf(self);
    return streamSuspend(() => {
      let i = 0;
      let attempt = 0;
      let lastStepIndex = -1;
      let stepAttempt = 0;
      let meta: PlanMetadata = { attempt: 0, stepIndex: 0 };
      let info: PlanAttempt | undefined;
      let started = 0n;
      let lastError: unknown;
      let hasError = false;

      const provideMeta = (st: RtStream): RtStream =>
        new RtStream(
          channelProvideServiceEffect(st.ch, PLAN_METADATA, () => {
            attempt = (attempt + 1) | 0;
            meta = { attempt, stepIndex: i | 0 };
            return meta;
          }),
        );

      const instrument = (st: RtStream): RtStream => {
        const begun = onStart(() => {
          const index = meta.stepIndex;
          if (index !== lastStepIndex) {
            lastStepIndex = index;
            stepAttempt = 0;
          }
          stepAttempt = (stepAttempt + 1) | 0;
          info = { attempt: meta.attempt, stepAttempt, stepIndex: index };
          started = clock().monotonic();
          return emitPlanEvent(onEvent, { _tag: ATTEMPT_START, _0: info });
        })(st);
        return new RtStream(
          channelOnExit(begun.ch, (exit) => {
            if (info === undefined) return undefined;
            const attemptInfo = info;
            info = undefined;
            const took = fromNanos(clock().monotonic() - started);
            return exit.cause === undefined
              ? emitPlanEvent(onEvent, { _tag: ATTEMPT_SUCCESS, _0: attemptInfo, _1: took })
              : emitPlanEvent(onEvent, {
                  _tag: ATTEMPT_FAILURE,
                  _0: attemptInfo,
                  _1: took,
                  _2: new Failure(exit.cause),
                });
          }),
        );
      };

      const loop: RtStream = streamSuspend(() => {
        const step = plan[i];
        if (step === undefined) return streamFail(lastError);
        let next = provideMeta(instrument(new RtStream(channelProvideLayer(src.ch, step.provide))));
        let received = false;
        if (hasError) {
          const errVal = lastError;
          let attempted = false;
          const wrapped = next;
          next = streamSuspend(() => {
            if (attempted) return wrapped;
            attempted = true;
            return streamFail(errVal);
          });
          const sch = stepRetries(step, false);
          if (sch !== undefined) next = streamRetryWithoutReset(next, sch);
        } else {
          const sch = stepRetries(step, true);
          if (sch !== undefined) next = streamRetryWithoutReset(next, sch);
        }
        if (preventFallback) {
          next = new RtStream(
            channelOnFirst(next.ch, () => {
              received = true;
            }),
          );
        }
        return streamCatchError(next, (errVal) => {
          i++;
          if (preventFallback && received) return streamFail(errVal);
          lastError = errVal;
          hasError = true;
          return loop;
        });
      });

      return loop;
    });
  };
