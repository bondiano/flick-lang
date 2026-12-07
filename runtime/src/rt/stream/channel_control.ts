// Channel control combinators: error recovery, taps, lifecycle hooks,
// repeat / retry / schedule, services / layers, tracing spans, and
// re-exports of concurrent merge / interruption ops (`channel_merge.ts`).
import {
  type Cause,
  type Exit,
  die,
  fail,
  failed,
  isFail,
  raise,
  succeeded,
  unwinds,
} from "../cause.ts";
import {
  type Run,
  Under,
  asExit,
  currentCtx,
  exitOf,
  extend,
  hosted,
  inCtx,
  isRun,
  raiseOf,
  uninterruptible,
} from "../fiber.ts";
import { implementation } from "../handle.ts";
import {
  type Layer,
  type Services,
  buildWith,
  currentMemo,
  servicesOf,
  withServices,
} from "../layer.ts";
import { Failure } from "../outcome.ts";
import { type Owner, addTo, finalize } from "../owner.ts";
import { DEFAULT_METADATA, METADATA, type Metadata, type Schedule } from "../effect/Schedule.ts";
import { type SpanOptions, annotateSpanCause, closeSpan, openSpan } from "../effect/Tracer.ts";
import { steppedOf, stepper } from "../schedule.ts";
import {
  type Channel,
  Done,
  type Pull,
  cleanExitValue,
  closeScopeExit,
  doneOf,
  firstTypedError,
  forkScope,
  fromPull,
  fromTransform,
  fromTransformBracket,
  isStep,
  transformPull,
} from "./pull.ts";
import {
  channelEmpty,
  channelFailCause,
  channelRepeatLoop,
  channelSuspend,
  channelUnwrap,
} from "./channel_core.ts";

export {
  channelHaltWhen,
  channelInterruptWhen,
  channelMerge,
  channelMergeAll,
  flickMerge,
  flickMergeAll,
  haltWhen,
  interruptWhen,
  mergeEffect,
  switchMap,
} from "./channel_merge.ts";

// ---------------------------------------------------------------------------
// Error recovery, taps, and lifecycle
// ---------------------------------------------------------------------------

function* catchCauseStep(
  upstream: Pull,
  scope: Owner,
  f: (cause: Cause) => Channel,
  state: { current: Pull; forked: Owner },
): Run {
  const exit = asExit(yield exitOf(state.current));
  const errCause = exit.cause;
  if (errCause === undefined) return exit.value;
  if (unwinds(errCause)) return raise(errCause);
  const toClose = state.forked;
  state.forked = forkScope(scope);
  const closed = asExit(yield uninterruptible(() => closeScopeExit(toClose, failed(errCause))));
  if (closed.cause !== undefined) return raiseOf(finalize(failed(errCause), closed));
  const next = f(errCause).transform(upstream, state.forked);
  state.current = next;
  const res = next();
  return isStep(res) ? yield res : res;
}

export const channelCatchCause = (self: Channel, f: (cause: Cause) => Channel): Channel =>
  fromTransform((upstream, scope) => {
    const forked = forkScope(scope);
    const pull = self.transform(upstream, forked);
    const state: { current: Pull; forked: Owner } = { current: pull, forked };
    const firstPull: Pull = () => catchCauseStep(upstream, scope, f, state);
    state.current = pull;
    return () => (state.current === pull ? firstPull() : state.current());
  });

export const channelCatchError = (self: Channel, f: (err: unknown) => Channel): Channel =>
  channelCatchCause(self, (cause) => {
    const typed = firstTypedError(cause);
    return typed === undefined ? channelFailCause(cause) : f(typed[0]);
  });

function* tapErrorStep(pull: Pull, f: (err: unknown) => unknown): Run {
  const exit = asExit(yield exitOf(pull));
  if (exit.cause === undefined) return exit.value;
  const typed = firstTypedError(exit.cause);
  if (typed !== undefined) {
    const eff = f(typed[0]);
    if (isStep(eff)) yield eff;
  }
  return raise(exit.cause);
}

export const channelTapError = (self: Channel, f: (err: unknown) => unknown): Channel =>
  transformPull(self, (pull) => () => tapErrorStep(pull, f));

function* tapCauseStep(cause: Cause, f: (cause: Cause) => unknown): Run {
  const eff = f(cause);
  if (isStep(eff)) yield eff;
  return raise(cause);
}

export const channelTapCause = (self: Channel, f: (cause: Cause) => unknown): Channel =>
  channelCatchCause(self, (cause) => fromPull(() => () => tapCauseStep(cause, f)));

function* onFirstStep(pull: Pull, f: (o: unknown) => unknown, state: { first: boolean }): Run {
  const raw = pull();
  const item = isStep(raw) ? yield raw : raw;
  if (item instanceof Done) return item;
  if (state.first) {
    state.first = false;
    const eff = f(item);
    if (isStep(eff)) yield eff;
  }
  return item;
}

export const channelOnFirst = (self: Channel, f: (o: unknown) => unknown): Channel =>
  transformPull(self, (pull) => {
    const state = { first: true };
    return () => (state.first ? onFirstStep(pull, f, state) : pull());
  });

export const channelOnEnd = (self: Channel, task: () => unknown): Channel =>
  transformPull(self, (pull) => () => {
    const raw = pull();
    if (isStep(raw)) return onEndAsync(raw, task);
    if (raw instanceof Done) return onEndRun(raw, task);
    return raw;
  });

function* onEndAsync(first: unknown, task: () => unknown): Run {
  const item = yield first;
  if (item instanceof Done) {
    const eff = task();
    if (isStep(eff)) yield eff;
  }
  return item;
}

function* onEndRun(done: Done, task: () => unknown): Run {
  const eff = task();
  if (isStep(eff)) yield eff;
  return done;
}

function* onStartTask(task: () => unknown, self: Channel): Run {
  const eff = task();
  if (isStep(eff)) yield eff;
  return self;
}

export const channelOnStart = (self: Channel, task: () => unknown): Channel =>
  channelUnwrap(() => onStartTask(task, self));

function* onExitPullAsync(first: unknown, ended: { value: unknown }): Run {
  const item = yield first;
  if (item instanceof Done) ended.value = item.value;
  return item;
}

export const channelOnExit = (self: Channel, finalizer: (exit: Exit) => unknown): Channel =>
  fromTransformBracket((upstream, scope, forked) => {
    const ended = { value: undefined as unknown };
    addTo(
      forked,
      (exit: Exit) => {
        const cleaned = cleanExitValue(exit);
        return finalizer(cleaned.cause !== undefined ? cleaned : succeeded(ended.value));
      },
      true,
    );
    const pull = self.transform(upstream, scope);
    return () => {
      const raw = pull();
      if (isStep(raw)) return onExitPullAsync(raw, ended);
      if (raw instanceof Done) ended.value = raw.value;
      return raw;
    };
  });

// ---------------------------------------------------------------------------
// Repeat, Retry, Schedule
// ---------------------------------------------------------------------------

function* repeatOnDoneStep(
  step: (input: unknown) => Run,
  metaRef: { meta: Metadata },
  d: unknown,
): Run {
  const stepped = steppedOf(yield step(d));
  if (stepped.done) return doneOf(d);
  metaRef.meta = stepped.meta;
  return undefined;
}

export const channelRepeat = (self: Channel, s: Schedule): Channel =>
  channelUnwrap(() => {
    const step = stepper(s);
    const metaRef = { meta: DEFAULT_METADATA };
    const withMeta = channelProvideServiceEffect(self, METADATA, () => metaRef.meta);
    return channelRepeatLoop(withMeta, (d) => repeatOnDoneStep(step, metaRef, d));
  });

function* retryWaitStep(
  s: Schedule,
  state: { step: ((input: unknown) => Run) | undefined; meta: Metadata },
  err: unknown,
  loop: () => Channel,
): Run {
  state.step ??= stepper(s);
  const stepped = steppedOf(yield state.step(err));
  if (stepped.done) return channelFailCause(fail(err));
  state.meta = stepped.meta;
  return loop();
}

export const channelRetry = (self: Channel, s: Schedule, resetOnFirst = true): Channel =>
  channelSuspend(() => {
    const state: { step: ((input: unknown) => Run) | undefined; meta: Metadata } = {
      step: undefined,
      meta: DEFAULT_METADATA,
    };
    const withMeta = channelProvideServiceEffect(self, METADATA, () => state.meta);
    const wrapped = resetOnFirst
      ? channelOnFirst(withMeta, () => {
          state.step = undefined;
        })
      : withMeta;
    const loop = (): Channel =>
      channelCatchError(wrapped, (err) => channelUnwrap(() => retryWaitStep(s, state, err, loop)));
    return loop();
  });

function* schedulePullStep(pull: Pull, step: (input: unknown) => Run): Run {
  const raw = pull();
  const item = isStep(raw) ? yield raw : raw;
  if (item instanceof Done) return item;
  const stepped = steppedOf(yield step(item));
  return stepped.done ? doneOf(stepped.meta.output) : item;
}

export const channelSchedule = (self: Channel, s: Schedule): Channel =>
  transformPull(self, (pull) => {
    const step = stepper(s);
    return () => schedulePullStep(pull, step);
  });

// ---------------------------------------------------------------------------
// Services, Layers, and Spans
// ---------------------------------------------------------------------------

export const channelProvideServices = (self: Channel, services: Services): Channel =>
  fromTransform((upstream, scope) => {
    const ctx = services.reduce((c, [tag, impl]) => extend(c, tag, impl), currentCtx());
    const pull = inCtx(ctx, () => self.transform(upstream, scope));
    return () => new Under(ctx, pull);
  });

function* provideServiceEffectInit(
  self: Channel,
  tag: object,
  make: () => unknown,
  upstream: Pull,
  scope: Owner,
  holder: { pull: Pull | undefined },
): Run {
  const raw = make();
  const impl = isStep(raw) ? yield raw : raw;
  const provided = channelProvideServices(self, [[tag, impl]]);
  const p = provided.transform(upstream, scope);
  holder.pull = p;
  const res = p();
  return isStep(res) ? yield res : res;
}

export const channelProvideServiceEffect = (
  self: Channel,
  tag: object,
  make: () => unknown,
): Channel =>
  fromTransform((upstream, scope) => {
    const holder: { pull: Pull | undefined } = { pull: undefined };
    return () => {
      if (holder.pull === undefined) {
        return provideServiceEffectInit(self, tag, make, upstream, scope, holder);
      }
      return holder.pull();
    };
  });

function* provideLayerInit(
  self: Channel,
  layer: Layer,
  upstream: Pull,
  scope: Owner,
  holder: { pull: Pull | undefined },
): Run {
  const services = servicesOf(yield buildWith(layer, currentMemo(), scope));
  const p = withServicesPull(self, services, upstream, scope);
  holder.pull = p;
  const res = p();
  return isStep(res) ? yield res : res;
}

const withServicesPull = (
  self: Channel,
  services: Services,
  upstream: Pull,
  scope: Owner,
): Pull => {
  const ctx = services.reduce((c, [tag, impl]) => extend(c, tag, impl), currentCtx());
  const inner = inCtx(ctx, () => self.transform(upstream, scope));
  return () => withServices(services, inner);
};

export const channelProvideLayer = (self: Channel, layer: Layer): Channel =>
  fromTransform((upstream, scope) => {
    const holder: { pull: Pull | undefined } = { pull: undefined };
    return () => {
      if (holder.pull === undefined) return provideLayerInit(self, layer, upstream, scope, holder);
      return holder.pull();
    };
  });

export const channelUpdateService = (
  self: Channel,
  tag: object,
  f: (impl: unknown) => unknown,
): Channel =>
  fromTransform((upstream, scope) => {
    const impl = implementation(tag);
    if (impl === undefined) return raise(die(`Service not found: ${String(Reflect.get(tag, "key"))}`));
    return channelProvideServices(self, [[tag, f(impl)]]).transform(upstream, scope);
  });

function* spanPullStep(pull: Pull, opened: ReturnType<typeof openSpan>): Run {
  const exit = asExit(yield exitOf(pull));
  if (exit.cause === undefined) return exit.value;
  const annotated = annotateSpanCause(opened, exit.cause);
  return raise(annotated ?? exit.cause);
}

export const channelWithSpan = (self: Channel, name: string, options: SpanOptions): Channel =>
  fromTransformBracket((upstream, scope, forked) => {
    const opened = openSpan(name, options);
    const ended = { value: undefined as unknown };
    addTo(
      forked,
      (exit: Exit) => {
        const cleaned = cleanExitValue(exit);
        closeSpan(opened, cleaned.cause !== undefined ? cleaned : succeeded(ended.value));
      },
      true,
    );
    let ctx = opened.services.reduce((c, [tag, impl]) => extend(c, tag, impl), currentCtx());
    if (opened.host !== undefined) ctx = hosted(ctx, opened.host);
    const inner = inCtx(ctx, () => self.transform(upstream, scope));
    const pull: Pull = () => new Under(ctx, inner);
    return () => {
      const res = spanPullStep(pull, opened);
      return onExitPullAsync(res, ended);
    };
  });

// ---------------------------------------------------------------------------
// Flick bindings
// ---------------------------------------------------------------------------

const catchChannel =
  (f: (err: unknown) => Channel) =>
  (self: Channel): Channel =>
    channelCatchError(self, f);
export { catchChannel as catch };

export const flickCatchCause =
  (f: (failure: Failure) => Channel) =>
  (self: Channel): Channel =>
    channelCatchCause(self, (c) => f(new Failure(c)));

export const tapError =
  (f: (err: unknown) => unknown) =>
  (self: Channel): Channel =>
    channelTapError(self, f);

export const flickTapCause =
  (f: (failure: Failure) => unknown) =>
  (self: Channel): Channel =>
    channelTapCause(self, (c) => f(new Failure(c)));

export const mapError =
  (f: (err: unknown) => unknown) =>
  (self: Channel): Channel =>
    channelCatchError(self, (err) => channelFailCause(fail(f(err))));

export const ignore = (self: Channel): Channel => channelCatchError(self, () => channelEmpty);
export const ignoreCause = (self: Channel): Channel => channelCatchCause(self, () => channelEmpty);

export const ensuring =
  (task: () => unknown) =>
  (self: Channel): Channel =>
    channelOnExit(self, () => task());

export const flickOnError =
  (f: (failure: Failure) => unknown) =>
  (self: Channel): Channel =>
    channelOnExit(self, (exit) => (exit.cause === undefined ? undefined : f(new Failure(exit.cause))));

export const flickOnExit =
  (f: (exit: Exit) => unknown) =>
  (self: Channel): Channel =>
    channelOnExit(self, f);

export const onStart =
  (task: () => unknown) =>
  (self: Channel): Channel =>
    channelOnStart(self, task);

export const onFirst =
  (f: (o: unknown) => unknown) =>
  (self: Channel): Channel =>
    channelOnFirst(self, f);

export const onEnd =
  (task: () => unknown) =>
  (self: Channel): Channel =>
    channelOnEnd(self, task);

export const repeat =
  (s: Schedule) =>
  (self: Channel): Channel =>
    channelRepeat(self, s);

export const retry =
  (s: Schedule) =>
  (self: Channel): Channel =>
    channelRetry(self, s, true);

export const schedule =
  (s: Schedule) =>
  (self: Channel): Channel =>
    channelSchedule(self, s);

export const provide =
  (layer: Layer) =>
  (self: Channel): Channel =>
    channelProvideLayer(self, layer);

export const provideService =
  (tag: object, impl: unknown) =>
  (self: Channel): Channel =>
    channelProvideServices(self, [[tag, impl]]);

export const provideServiceEffect =
  (tag: object, task: () => unknown) =>
  (self: Channel): Channel =>
    channelProvideServiceEffect(self, tag, task);

export const updateService =
  (tag: object, f: (impl: unknown) => unknown) =>
  (self: Channel): Channel =>
    channelUpdateService(self, tag, f);

export const flickWithSpan =
  (name: string, options: SpanOptions) =>
  (self: Channel): Channel =>
    channelWithSpan(self, name, options);

export { isFail, isRun };
