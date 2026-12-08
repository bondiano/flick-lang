// Core Channel transformations, buffering, runners, and re-exports of
// constructors (`channel_sources.ts`) and pipeline ops (`channel_pipeline.ts`).
import { fail, raise, succeeded } from "../cause.ts";
import {
  type Run,
  asExit,
  chunkShouldYield,
  currentOwner,
  exitOf,
  isRun,
  uninterruptible,
  yieldNow,
} from "../fiber.ts";
import { type Owner, addTo, closeOwn } from "../owner.ts";
import {
  type Queue,
  end as endQueue,
  offer as queueOffer,
  offerAll as queueOfferAll,
} from "../effect/Queue.ts";
import {
  type BufferOptions,
  type Channel,
  Done,
  type Pull,
  asChunk,
  asNumber,
  channelOf,
  closeScopeExit,
  doneOf,
  firstTypedError,
  forkIn,
  forkScope,
  fromTransform,
  haltPull,
  isStep,
  queueOfBuffer,
  runCollectChannel,
  runCountChannel,
  runDrainChannel,
  runFoldChannel,
  runFoldEffectChannel,
  runForEachChannel,
  runForEachWhileChannel,
  runHeadChannel,
  runLastChannel,
  runWith,
  toPullScoped,
  transformPull,
} from "./pull.ts";
import { fromQueue, fromQueueArray } from "./channel_sources.ts";
import { mapStepAsync } from "./channel_pipeline.ts";

export {
  DefaultChunkSize,
  type ReadableStreamOptions,
  type TransformStreamOptions,
  type WritableStreamOptions,
  channelAcquireUseRelease,
  channelEmpty,
  channelEnd,
  channelFailCause,
  channelFromArray,
  channelFromEffect,
  channelFromIterableArray,
  channelIdentity,
  channelSucceed,
  channelSuspend,
  channelUnwrap,
  empty,
  end,
  endSync,
  fail,
  failSync,
  flickAcquireRelease,
  flickAcquireUseRelease,
  flickCallback,
  flickCallbackArray,
  flickFailCause,
  flickFailCauseSync,
  flickFromListChunked,
  fromArray,
  fromAsyncIterable,
  fromAsyncIterableArray,
  fromChunk,
  fromEffect,
  fromEffectDone,
  fromEffectDrain,
  fromQueue,
  fromQueueArray,
  fromReadableStream,
  fromSchedule,
  fromTransformStream,
  fromWritableStream,
  identity,
  never,
  succeed,
  suspend,
  sync,
  unwrap,
} from "./channel_sources.ts";

export {
  channelDecodeText,
  channelEncodeText,
  channelFilterArray,
  channelFilterMap,
  channelPipeTo,
  channelPipeToOrFail,
  channelSplitLines,
  filter,
  filterArray,
  filterArrayEffect,
  filterEffect,
  filterMap,
  filterMapArray,
  filterMapArrayEffect,
  filterMapEffect,
  flickDecodeText,
  flickEncodeText,
  mapAccum,
  pipeTo,
  pipeToOrFail,
  scan,
  scanEffect,
  splitLines,
} from "./channel_pipeline.ts";

// ---------------------------------------------------------------------------
// Internal async helpers (all top-level column-0 generators)
// ---------------------------------------------------------------------------

function* resolveDoneStep(step: unknown, f: (d: unknown) => unknown): Run {
  const item = yield step;
  if (item instanceof Done) {
    const mapped = f(item.value);
    return doneOf(isStep(mapped) ? yield mapped : mapped);
  }
  return item;
}

function* tapStepAsync(step: unknown, f: (o: unknown) => unknown): Run {
  const item = yield step;
  if (item instanceof Done) return item;
  const eff = f(item);
  if (isStep(eff)) yield eff;
  return item;
}

function* tapOnlyAsync(item: unknown, eff: unknown): Run {
  yield eff;
  return item;
}

function* runIntoQueueLoop(pull: Pull, q: Queue, arrays: boolean): Run {
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = pull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return item;
    if (arrays) {
      yield queueOfferAll(asChunk(item))(q);
    } else {
      yield queueOffer(item)(q);
    }
  }
}

function* intoQueueStep(self: Channel, q: Queue, arrays: boolean): Run {
  const exit = asExit(yield exitOf(() => runWith(self, (pull) => runIntoQueueLoop(pull, q, arrays))));
  if (exit.cause === undefined) endQueue(q);
  else q.failCause(exit.cause);
  return undefined;
}

function* mapInputErrorStep(upstream: Pull, f: (err: unknown) => unknown): Run {
  const exit = asExit(yield exitOf(upstream));
  if (exit.cause === undefined) return exit.value;
  const typed = firstTypedError(exit.cause);
  if (typed === undefined) return raise(exit.cause);
  const mapped = f(typed[0]);
  return raise(fail(isStep(mapped) ? yield mapped : mapped));
}

function* flatMapLoop(
  pull: Pull,
  f: (o: unknown) => Channel,
  upstream: Pull,
  scope: Owner,
  state: { child: Pull | undefined; childScope: Owner | undefined },
): Run {
  for (;;) {
    if (state.child === undefined) {
      const raw = pull();
      const o = isStep(raw) ? yield raw : raw;
      if (o instanceof Done) return o;
      state.childScope ??= forkScope(scope);
      state.child = f(o).transform(upstream, state.childScope);
    }
    const raw = state.child();
    const item = isStep(raw) ? yield raw : raw;
    if (!(item instanceof Done)) return item;
    state.child = undefined;
    const cs = state.childScope;
    if (cs !== undefined) {
      const closed = closeOwn(cs, succeeded(item.value));
      if (isRun(closed)) {
        state.childScope = undefined;
        const c = asExit(yield uninterruptible(() => closed));
        if (c.cause !== undefined) return raise(c.cause);
      } else {
        if (closed.cause !== undefined) return raise(closed.cause);
        state.childScope = undefined;
      }
    }
  }
}

function* concatWithStep(
  f: (d: unknown) => Channel,
  upstream: Pull,
  scope: Owner,
  forked: Owner,
  holder: { current: Pull | undefined },
  rawFirst: unknown,
): Run {
  const item = isStep(rawFirst) ? yield rawFirst : rawFirst;
  if (!(item instanceof Done)) return item;
  const closed = asExit(yield uninterruptible(() => closeScopeExit(forked, succeeded(item.value))));
  if (closed.cause !== undefined) return raise(closed.cause);
  const next = f(item.value).transform(upstream, scope);
  holder.current = next;
  const res = next();
  return isStep(res) ? yield res : res;
}

function* orElseIfEmptyStep(
  first: Pull,
  f: (d: unknown) => Channel,
  upstream: Pull,
  scope: Owner,
  forked: Owner,
  holder: { current: Pull | undefined },
  rawFirst: unknown,
): Run {
  const item = isStep(rawFirst) ? yield rawFirst : rawFirst;
  if (!(item instanceof Done)) {
    holder.current = first;
    return item;
  }
  const closed = asExit(yield uninterruptible(() => closeScopeExit(forked, succeeded(item.value))));
  if (closed.cause !== undefined) return raise(closed.cause);
  const next = f(item.value).transform(upstream, scope);
  holder.current = next;
  const res = next();
  return isStep(res) ? yield res : res;
}

function* drainPullLoop(pull: Pull): Run {
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = pull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return item;
  }
}

function* repeatLoopStep(
  self: Channel,
  upstream: Pull,
  scope: Owner,
  onDone: (d: unknown) => unknown,
  state: { current: Pull | undefined; runScope: Owner | undefined },
): Run {
  for (;;) {
    if (state.current === undefined) {
      state.runScope = forkScope(scope);
      state.current = self.transform(upstream, state.runScope);
    }
    const raw = state.current();
    const item = isStep(raw) ? yield raw : raw;
    if (!(item instanceof Done)) return item;
    state.current = undefined;
    const rs = state.runScope;
    state.runScope = undefined;
    if (rs !== undefined) {
      const closed = asExit(yield uninterruptible(() => closeScopeExit(rs, succeeded(item.value))));
      if (closed.cause !== undefined) return raise(closed.cause);
    }
    const after = onDone(item.value);
    const decided = isStep(after) ? yield after : after;
    if (decided instanceof Done) return decided;
  }
}

function* bufferProducer(pull: Pull, q: Queue, arrays: boolean): Run {
  const exit = asExit(yield exitOf(() => runIntoQueueLoop(pull, q, arrays)));
  if (exit.cause === undefined) endQueue(q);
  else q.failCause(exit.cause);
  return undefined;
}

function* mapDoneResultAsync(step: unknown): Run {
  return doneOf(yield step);
}

function* flattenArrayAsync(
  pull: Pull,
  first: unknown,
  setArr: (next: ReadonlyArray<unknown>) => void,
): Run {
  let item = yield first;
  for (;;) {
    if (item instanceof Done) return item;
    const arr = asChunk(item);
    if (arr.length > 0) {
      setArr(arr.slice(1));
      return arr[0];
    }
    const raw = pull();
    item = isStep(raw) ? yield raw : raw;
  }
}

// ---------------------------------------------------------------------------
// Core transformations and buffering
// ---------------------------------------------------------------------------

export const channelMap = (self: Channel, f: (o: unknown) => unknown): Channel =>
  transformPull(self, (pull) => () => {
    const raw = pull();
    if (isStep(raw)) return mapStepAsync(raw, f);
    if (raw instanceof Done) return raw;
    return f(raw);
  });

export const channelMapDone = (self: Channel, f: (d: unknown) => unknown): Channel =>
  transformPull(self, (pull) => () => {
    const raw = pull();
    if (isStep(raw)) return resolveDoneStep(raw, f);
    if (raw instanceof Done) {
      const mapped = f(raw.value);
      return isStep(mapped) ? mapDoneResultAsync(mapped) : doneOf(mapped);
    }
    return raw;
  });

export const map =
  (f: (o: unknown) => unknown) =>
  (self: Channel): Channel =>
    channelMap(self, f);

export const mapEffect =
  (f: (o: unknown) => unknown) =>
  (self: Channel): Channel =>
    channelMap(self, f);

export const tap =
  (f: (o: unknown) => unknown) =>
  (self: Channel): Channel =>
    transformPull(self, (pull) => () => {
      const raw = pull();
      if (isStep(raw)) return tapStepAsync(raw, f);
      if (raw instanceof Done) return raw;
      const eff = f(raw);
      return isStep(eff) ? tapOnlyAsync(raw, eff) : raw;
    });

export const mapDone =
  (f: (d: unknown) => unknown) =>
  (self: Channel): Channel =>
    channelMapDone(self, f);

export const mapDoneEffect =
  (f: (d: unknown) => unknown) =>
  (self: Channel): Channel =>
    channelMapDone(self, f);

export const mapInput =
  (f: (i: unknown) => unknown) =>
  (self: Channel): Channel =>
    fromTransform((upstream, scope) =>
      self.transform(() => {
        const raw = upstream();
        if (isStep(raw)) return mapStepAsync(raw, f);
        if (raw instanceof Done) return raw;
        return f(raw);
      }, scope),
    );

export const mapInputError =
  (f: (err: unknown) => unknown) =>
  (self: Channel): Channel =>
    fromTransform((upstream, scope) =>
      self.transform(() => mapInputErrorStep(upstream, f), scope),
    );

export const channelFlatMap = (self: Channel, f: (o: unknown) => Channel): Channel =>
  fromTransform((upstream, scope) => {
    const pull = self.transform(upstream, scope);
    const state: { child: Pull | undefined; childScope: Owner | undefined } = {
      child: undefined,
      childScope: undefined,
    };
    return () => flatMapLoop(pull, f, upstream, scope, state);
  });

export const flatMap =
  (f: (o: unknown) => Channel) =>
  (self: Channel): Channel =>
    channelFlatMap(self, f);

export const flatten = (self: Channel): Channel => channelFlatMap(self, (ch) => channelOf(ch));

export const channelFlattenArray = (self: Channel): Channel =>
  transformPull(self, (pull) => {
    let arr: ReadonlyArray<unknown> = [];
    let idx = 0;
    return () => {
      while (idx >= arr.length) {
        const raw = pull();
        if (isStep(raw)) return flattenArrayAsync(pull, raw, (next) => { arr = next; idx = 0; });
        if (raw instanceof Done) return raw;
        arr = asChunk(raw);
        idx = 0;
      }
      return arr[idx++];
    };
  });

export const flattenArray = (self: Channel): Channel => channelFlattenArray(self);

export const channelConcatWith = (self: Channel, f: (d: unknown) => Channel): Channel =>
  fromTransform((upstream, scope) => {
    const forked = forkScope(scope);
    const holder: { current: Pull | undefined } = { current: undefined };
    return () => {
      if (holder.current === undefined) {
        const first = self.transform(upstream, forked);
        holder.current = () => {
          const raw = first();
          if (isStep(raw) || raw instanceof Done) {
            return concatWithStep(f, upstream, scope, forked, holder, raw);
          }
          return raw;
        };
      }
      return holder.current();
    };
  });

export const concatWith =
  (f: (d: unknown) => Channel) =>
  (self: Channel): Channel =>
    channelConcatWith(self, f);

export const concat =
  (that: Channel) =>
  (self: Channel): Channel =>
    channelConcatWith(self, () => that);

export const channelOrElseIfEmpty = (self: Channel, f: (d: unknown) => Channel): Channel =>
  fromTransform((upstream, scope) => {
    const forked = forkScope(scope);
    const holder: { current: Pull | undefined } = { current: undefined };
    return () => {
      if (holder.current === undefined) {
        const first = self.transform(upstream, forked);
        holder.current = () => {
          const raw = first();
          if (isStep(raw) || raw instanceof Done) {
            return orElseIfEmptyStep(first, f, upstream, scope, forked, holder, raw);
          }
          holder.current = first;
          return raw;
        };
      }
      return holder.current();
    };
  });

export const orElseIfEmpty =
  (f: (d: unknown) => Channel) =>
  (self: Channel): Channel =>
    channelOrElseIfEmpty(self, f);

export const channelDrain = (self: Channel): Channel =>
  transformPull(self, (pull) => () => drainPullLoop(pull));

export const drain = (self: Channel): Channel => channelDrain(self);

export const channelRepeatLoop = (self: Channel, onDone: (d: unknown) => unknown): Channel =>
  fromTransform((upstream, scope) => {
    const state: { current: Pull | undefined; runScope: Owner | undefined } = {
      current: undefined,
      runScope: undefined,
    };
    return () => repeatLoopStep(self, upstream, scope, onDone, state);
  });

export const forever = (self: Channel): Channel => channelRepeatLoop(self, () => undefined);

export const channelBuffer = (self: Channel, options: BufferOptions, arrays: boolean): Channel =>
  fromTransform((upstream, scope) => {
    const pull = self.transform(upstream, scope);
    const q = queueOfBuffer(options);
    addTo(scope, () => {
      q.shutdown();
    }, true);
    forkIn(scope, () => bufferProducer(pull, q, arrays));
    return (arrays ? fromQueueArray(q) : fromQueue(q)).transform(haltPull, scope);
  });

export const flickBuffer =
  (options: BufferOptions) =>
  (self: Channel): Channel =>
    channelBuffer(self, options, false);

export const flickBufferArray =
  (options: BufferOptions) =>
  (self: Channel): Channel =>
    channelBuffer(self, options, true);

// ---------------------------------------------------------------------------
// Runners
// ---------------------------------------------------------------------------

export const runCollect = (self: Channel): Run => runCollectChannel(self);
export const runCount = (self: Channel): Run => runCountChannel(self);
export const runDrain = (self: Channel): Run => runDrainChannel(self);
export const runHead = (self: Channel): Run => runHeadChannel(self);
export const runLast = (self: Channel): Run => runLastChannel(self);

export const runFold =
  (initial: (unit: undefined) => unknown, f: (z: unknown, o: unknown) => unknown) =>
  (self: Channel): Run =>
    runFoldChannel(self, initial(undefined), f);

export const runFoldEffect =
  (initial: (unit: undefined) => unknown, f: (z: unknown, o: unknown) => unknown) =>
  (self: Channel): Run =>
    runFoldEffectChannel(self, initial(undefined), f);

export const runForEach =
  (f: (o: unknown) => unknown) =>
  (self: Channel): Run =>
    runForEachChannel(self, f);

export const runForEachWhile =
  (f: (o: unknown) => unknown) =>
  (self: Channel): Run =>
    runForEachWhileChannel(self, f);

function* mkUint8ArrayLoop(pull: Pull): Run {
  const out: Array<number> = [];
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = pull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return out;
    const chunk = asChunk(item);
    for (let i = 0; i < chunk.length; i++) {
      const bytes = asChunk(chunk[i]);
      for (let j = 0; j < bytes.length; j++) out.push(asNumber(bytes[j]));
    }
  }
}

export const flickMkUint8Array = (self: Channel): Run => runWith(self, mkUint8ArrayLoop);

export const runIntoQueue =
  (q: Queue) =>
  (self: Channel): Run =>
    intoQueueStep(self, q, false);

export const runIntoQueueArray =
  (q: Queue) =>
  (self: Channel): Run =>
    intoQueueStep(self, q, true);

const toQueueScoped = (options: BufferOptions, self: Channel, arrays: boolean): Queue => {
  const owner = currentOwner();
  if (owner === undefined) throw new Error("Channel.to_queue requires a scope");
  const q = queueOfBuffer(options);
  addTo(owner, () => {
    q.shutdown();
  }, true);
  forkIn(owner, () => intoQueueStep(self, q, arrays));
  return q;
};

export const flickToQueue =
  (options: BufferOptions) =>
  (self: Channel): Queue =>
    toQueueScoped(options, self, false);

export const flickToQueueArray =
  (options: BufferOptions) =>
  (self: Channel): Queue =>
    toQueueScoped(options, self, true);

export { toPullScoped };
