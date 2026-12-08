// Schedule and fiber conversions across the RT <-> Effect-TS boundary.
import {
  Cause as ECause,
  Context,
  Duration as EDuration,
  Effect,
  Exit as EExit,
  Fiber as EFiber,
  Option as EOption,
  Schedule as ESchedule,
} from "effect";

import { FlickFiber as HostFlickFiber } from "./owner.ts";
import { raise } from "@flick-lang/runtime/rt/cause";
import { type Run, awaitFiber, currentCtx, currentFiber, forkNow, asExit, raiseOf } from "@flick-lang/runtime/rt/fiber";
import { Duration } from "@flick-lang/runtime/rt/duration";
import { FlickFiber as NativeFlickFiber } from "@flick-lang/runtime/rt/owner";
import { Schedule as NativeSchedule, outOf } from "@flick-lang/runtime/rt/effect/Schedule";
import { callEffect, causeFromEffect, fromEffect } from "./bridge_runtime.ts";
import { durationFromEffect, durationToEffect } from "./bridge_duration.ts";
import { KERNEL, hostOf } from "./bridge_host.ts";

type EffectFiber = EFiber.Fiber<unknown, unknown>;

/** A native schedule's steps as Effect pulls, preserving delays and completion. */
export const scheduleToEffect = (value: unknown): unknown => {
  if (!(value instanceof NativeSchedule)) return value;
  return ESchedule.fromStep(Effect.sync(() => {
    const step = value.start();
    return (now: number, input: unknown) => Effect.flatMap(callEffect(() => step(now, input)), (out) => {
      const [output, delay, done] = outOf(out);
      if (done) return ECause.done(durationToEffect(output));
      const duration = delay.nanos === undefined ? EDuration.millis(delay.millis) : EDuration.nanos(delay.nanos);
      const result: [unknown, EDuration.Duration] = [durationToEffect(output), duration];
      return Effect.succeed(result);
    });
  }));
};

const isScheduleStep = (value: unknown): value is (now: number, input: unknown) => Effect.Effect<unknown, unknown> =>
  typeof value === "function";

/** An Effect schedule as native steps, with a fresh stepper for each run. */
export const scheduleFromEffect = (value: unknown): unknown => {
  if (!ESchedule.isSchedule(value)) return value;
  return new NativeSchedule(() => {
    let step: unknown;
    return (now, input) => (function* (): Run {
      if (!isScheduleStep(step)) step = yield fromEffect(ESchedule.toStep(value));
      if (!isScheduleStep(step)) throw new TypeError("an Effect schedule did not provide a step");
      const outcome: unknown = yield fromEffect(Effect.exit(step(now, input)));
      if (!EExit.isExit(outcome)) throw new TypeError("an Effect schedule did not provide an exit");
      if (EExit.isSuccess(outcome)) {
        const pair: unknown = outcome.value;
        if (!Array.isArray(pair) || pair.length !== 2 || !EDuration.isDuration(pair[1]))
          throw new TypeError("an Effect schedule did not provide an output and duration");
        const delay = durationFromEffect(pair[1]);
        if (!(delay instanceof Duration)) throw new TypeError("an Effect schedule gave an invalid duration");
        const out: [unknown, Duration, boolean] = [durationFromEffect(pair[0]), delay, false];
        return out;
      }
      const failure = ECause.findErrorOption(outcome.cause);
      if (EOption.isSome(failure) && ECause.isDone(failure.value)) {
        const out: [unknown, Duration, boolean] = [durationFromEffect(failure.value.value), new Duration(0), true];
        return out;
      }
      return raise(causeFromEffect(outcome.cause));
    })();
  });
};

const nativeFibers = /*#__PURE__*/ new WeakMap<EffectFiber, NativeFlickFiber>();
const hostFibers = /*#__PURE__*/ new WeakMap<NativeFlickFiber, HostFlickFiber<unknown, unknown>>();

/** An Effect child as a native Fiber; native interruption waits for the Effect child to settle. */
export const fiberFromEffect = (value: unknown): unknown => {
  if (!(value instanceof HostFlickFiber)) return value;
  const ef: EffectFiber = value.fiber;
  const found = nativeFibers.get(ef);
  if (found !== undefined) return found;
  const native = forkNow(() => fromEffect(EFiber.join(ef)), currentCtx());
  native.interrupt = (by: number): void => { ef.interruptUnsafe(by); };
  const wrapped = new NativeFlickFiber(native);
  nativeFibers.set(ef, wrapped);
  hostFibers.set(wrapped, value);
  return wrapped;
};

function* joinNative(fiber: NativeFlickFiber): Run {
  return raiseOf(asExit(yield awaitFiber(fiber.fiber)));
}

/** A native child as an Effect Fiber for collections that own or interrupt it. */
export const fiberToEffect = (value: unknown): unknown => {
  if (!(value instanceof NativeFlickFiber)) return value;
  const found = hostFibers.get(value);
  if (found !== undefined) return found;
  const ctx = currentCtx();
  const by = currentFiber().id;
  const services = Context.add(hostOf(ctx), KERNEL, ctx);
  const ef = Effect.runForkWith(services)(Effect.onInterrupt(
    callEffect(() => joinNative(value)),
    () => Effect.sync(() => value.fiber.interrupt(by)),
  ));
  const wrapped = new HostFlickFiber(ef);
  hostFibers.set(value, wrapped);
  nativeFibers.set(ef, value);
  return wrapped;
};
