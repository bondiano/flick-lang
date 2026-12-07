// Element maps, taps, concurrent mapEffect, filters, time-based transforms
// (debounce, throttle), buffering, and re-exports from `stream_basic.ts`,
// `stream_slice.ts`, and `stream_stateful.ts`.
import { type Data, type Option, type Result, err, ok } from "../../core/data.ts";
import { constructorName } from "../../tags.ts";
import { type Cause, raise } from "../cause.ts";
import { clock } from "../clock.ts";
import { type Duration, durationHooks, fromMillis, sleep } from "../duration.ts";
import {
  type Fiber,
  type Run,
  Suspend,
  asExit,
  awaitFiber,
  exitOf,
  raiseOf,
  schedule,
} from "../fiber.ts";
import { type Owner, addTo } from "../owner.ts";
import { Latch, await as latchAwait, close as latchClose, open as latchOpen } from "../effect/Latch.ts";
import { Queue, end as endQueue, offer as queueOffer } from "../effect/Queue.ts";
import {
  type BufferOptions,
  type Channel,
  DONE_UNIT,
  Done,
  type Pull,
  RtStream,
  Semaphore,
  asChunk,
  asNumber,
  asTask,
  concurrencyOf,
  forkIn,
  fromTransformBracket,
  haltPull,
  isStep,
  streamOf,
  takePermit,
} from "./pull.ts";
import { map, mapChunksSync, streamMapEffectSeq } from "./stream_basic.ts";
import {
  channelBuffer,
  channelFilterArray,
  channelFlattenArray,
  channelMap,
  fromQueue,
} from "./channel_core.ts";
import {
  channelCatchError,
  channelTapError,
  mapError as channelMapError,
} from "./channel_control.ts";
import { chunkStream, onChannel, streamTransformPull } from "./stream_core.ts";
import { ScopeFibers } from "./stream_slice.ts";

export { filter, map, mapChunksSync, mapEffect, streamMapEffectSeq } from "./stream_basic.ts";
export {
  ScopeFibers,
  drop,
  dropRight,
  dropUntil,
  dropUntilEffect,
  dropWhile,
  dropWhileEffect,
  dropWhileFilter,
  streamConcat,
  streamMapAccumArray,
  take,
  takeRight,
  takeUntil,
  takeUntilEffect,
  takeWhile,
  takeWhileEffect,
  takeWhileFilter,
  when,
} from "./stream_slice.ts";
export {
  accumulate,
  changes,
  changesWith,
  changesWithEffect,
  chunks,
  collect,
  flickMapAccum,
  flickMapAccumArray,
  flickMapAccumArrayEffect,
  flickMapAccumEffect,
  flickScan,
  flickScanEffect,
  groupAdjacentBy,
  grouped,
  intersperse,
  intersperseAffixes,
  rechunk,
  sliding,
  slidingSize,
  split,
} from "./stream_stateful.ts";

/** Waits until `duration` elapses or `latch` opens; returns `true` when the timer fired. */
const sleepOrOpen = (d: Duration, latch: Latch): Suspend =>
  new Suspend((resolve) => {
    if (latch.isOpen) {
      resolve(false);
      return undefined;
    }
    const millis = durationHooks.millis(d);
    if (millis <= 0) {
      schedule(() => resolve(true));
      return undefined;
    }
    let settled = false;
    let cancelTimer: (() => void) | undefined;
    const onLatch = (): void => {
      if (settled) return;
      settled = true;
      cancelTimer?.();
      resolve(false);
    };
    latch.waiters.add(onLatch);
    if (millis !== Infinity) {
      cancelTimer = clock().timer(millis, () => {
        if (settled) return;
        settled = true;
        latch.waiters.delete(onLatch);
        resolve(true);
      });
    }
    return () => {
      settled = true;
      latch.waiters.delete(onLatch);
      cancelTimer?.();
    };
  });

// ---------------------------------------------------------------------------
// Maps, Taps, and Concurrent MapEffect
// ---------------------------------------------------------------------------

const asStream =
  (b: unknown) =>
  (self: RtStream): RtStream =>
    mapChunksSync(streamOf(self), (chunk) => {
      const out: Array<unknown> = [];
      for (let i = 0; i < chunk.length; i++) out.push(b);
      return out;
    });
export { asStream as as };

export const mapError =
  (f: (err: unknown) => unknown) =>
  (self: RtStream): RtStream =>
    onChannel(self, channelMapError(f));

export const mapBoth =
  (options: { readonly onElement: (a: unknown) => unknown; readonly onError: (e: unknown) => unknown }) =>
  (self: RtStream): RtStream =>
    mapError(options.onError)(map(options.onElement)(self));

export const mapArray =
  (f: (chunk: ReadonlyArray<unknown>) => ReadonlyArray<unknown>) =>
  (self: RtStream): RtStream =>
    onChannel(self, (c) => channelMap(c, (chunk) => f(asChunk(chunk))));

export const mapArrayEffect =
  (f: (chunk: ReadonlyArray<unknown>) => unknown) =>
  (self: RtStream): RtStream =>
    onChannel(self, (c) => channelMap(c, (chunk) => f(asChunk(chunk))));

// Concurrent mapEffect (ordered and unordered)
function* parUnorderedTask(
  o: unknown,
  f: (o: unknown) => unknown,
  q: Queue,
  permits: Semaphore | undefined,
  state: { running: number; doneLatch: Latch },
): Run {
  try {
    const exit = asExit(yield exitOf(() => f(o)));
    if (exit.cause !== undefined) q.failCause(exit.cause);
    else yield queueOffer(exit.value)(q);
  } finally {
    permits?.release();
    state.running--;
    if (state.running === 0) latchOpen(state.doneLatch);
  }
  return undefined;
}

function* parUnorderedDriver(
  pull: Pull,
  f: (o: unknown) => unknown,
  q: Queue,
  fibers: ScopeFibers,
  permits: Semaphore | undefined,
): Run {
  const state = { running: 0, doneLatch: new Latch(true) };
  const exit = asExit(
    yield exitOf(() => parUnorderedLoop(pull, f, q, fibers, permits, state)),
  );
  if (exit.cause === undefined) {
    yield latchAwait(state.doneLatch);
    endQueue(q);
  } else {
    q.failCause(exit.cause);
  }
  return undefined;
}

function* parUnorderedLoop(
  pull: Pull,
  f: (o: unknown) => unknown,
  q: Queue,
  fibers: ScopeFibers,
  permits: Semaphore | undefined,
  state: { running: number; doneLatch: Latch },
): Run {
  for (;;) {
    if (permits !== undefined) yield takePermit(permits);
    const raw = pull();
    const o = isStep(raw) ? yield raw : raw;
    if (o instanceof Done) {
      permits?.release();
      return undefined;
    }
    state.running++;
    latchClose(state.doneLatch);
    fibers.fork(() => parUnorderedTask(o, f, q, permits, state));
  }
}

function* parOrderedDrain(effects: Queue, q: Queue, scope: Owner): Run {
  const exit = asExit(yield exitOf(() => parOrderedDrainLoop(effects, q, scope)));
  if (exit.cause === undefined) endQueue(q);
  else q.failCause(exit.cause);
  return undefined;
}

function* parOrderedDrainLoop(effects: Queue, q: Queue, scope: Owner): Run {
  const take = fromQueue(effects).transform(haltPull, scope);
  for (;;) {
    const raw = take();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return undefined;
    const joinFn = asTask(item);
    const val = yield joinFn();
    yield queueOffer(val)(q);
  }
}

function* parJoinFiber(f: Fiber): Run {
  return raiseOf(asExit(yield awaitFiber(f)));
}

function* parOrderedProducer(
  pull: Pull,
  f: (o: unknown) => unknown,
  effects: Queue,
  q: Queue,
  fibers: ScopeFibers,
): Run {
  const failState = { cause: undefined as Cause | undefined };
  const exit = asExit(
    yield exitOf(() => parOrderedProducerLoop(pull, f, effects, q, fibers, failState)),
  );
  if (exit.cause === undefined) {
    endQueue(effects);
  } else {
    const c = exit.cause;
    yield queueOffer(() => failJoin(c))(effects);
    effects.failCause(c);
  }
  return undefined;
}

// oxlint-disable-next-line require-yield -- raises stored failure
function* failJoin(cause: Cause): Run {
  return raise(cause);
}

function* parOrderedProducerLoop(
  pull: Pull,
  f: (o: unknown) => unknown,
  effects: Queue,
  q: Queue,
  fibers: ScopeFibers,
  failState: { cause: Cause | undefined },
): Run {
  for (;;) {
    const raw = pull();
    const o = isStep(raw) ? yield raw : raw;
    if (o instanceof Done) return undefined;
    if (failState.cause !== undefined) return raise(failState.cause);
    const running = fibers.fork(() => f(o));
    running.observe((ex) => {
      if (ex.cause !== undefined && failState.cause === undefined) {
        failState.cause = ex.cause;
        q.failCause(ex.cause);
      }
    });
    yield queueOffer(() => parJoinFiber(running))(effects);
  }
}

export const channelMapEffectPar = (
  self: Channel,
  f: (o: unknown) => unknown,
  n: number,
  unordered: boolean,
): Channel =>
  fromTransformBracket((upstream, scope, forked) => {
    const pull = self.transform(upstream, scope);
    const q = new Queue(0, "suspend");
    addTo(forked, () => {
      q.shutdown();
    }, true);
    const fibers = new ScopeFibers(forked);
    if (unordered) {
      const permits = Number.isFinite(n) ? new Semaphore(Math.max(1, n)) : undefined;
      forkIn(forked, () => parUnorderedDriver(pull, f, q, fibers, permits));
      return fromQueue(q).transform(haltPull, forked);
    }
    const effectsCap = Number.isFinite(n) ? Math.max(0, n - 2) : Infinity;
    const effects = new Queue(effectsCap, "suspend");
    addTo(forked, () => {
      effects.shutdown();
    }, true);
    forkIn(forked, () => parOrderedDrain(effects, q, forked));
    forkIn(forked, () => parOrderedProducer(pull, f, effects, q, fibers));
    return fromQueue(q).transform(haltPull, forked);
  });

export const streamMapEffect = (
  self: RtStream,
  f: (a: unknown) => unknown,
  n: number,
  unordered: boolean,
): RtStream => {
  if (n <= 1) return streamMapEffectSeq(self, f);
  const elements = channelFlattenArray(self.ch);
  const mapped = channelMapEffectPar(elements, f, n, unordered);
  return new RtStream(channelMap(mapped, (b) => [b]));
};

export const flickMapEffectPar =
  (options: { readonly concurrency: Option<number>; readonly unordered: boolean }, f: (a: unknown) => unknown) =>
  (self: RtStream): RtStream =>
    streamMapEffect(streamOf(self), f, concurrencyOf(options.concurrency), options.unordered);

export const flattenEffect = (self: RtStream): RtStream =>
  streamMapEffectSeq(streamOf(self), (task) => asTask(task)());

export const result = (self: RtStream): RtStream => {
  const mapped = map((a) => ok(a))(streamOf(self));
  return new RtStream(
    channelCatchError(mapped.ch, (e) => chunkStream([err(e)]).ch),
  );
};

function* tapElemAsync(a: unknown, step: unknown): Run {
  yield step;
  return a;
}

export const tap =
  (f: (a: unknown) => unknown) =>
  (self: RtStream): RtStream =>
    streamMapEffectSeq(streamOf(self), (a) => {
      const r = f(a);
      return isStep(r) ? tapElemAsync(a, r) : a;
    });

export const tapBoth =
  (options: { readonly onElement: (a: unknown) => unknown; readonly onError: (e: unknown) => unknown }) =>
  (self: RtStream): RtStream =>
    tap(options.onElement)(onChannel(self, (c) => channelTapError(c, options.onError)));

// ---------------------------------------------------------------------------
// Filters
// ---------------------------------------------------------------------------

export const filterMap =
  (f: (a: unknown) => Result<unknown, unknown>) =>
  (self: RtStream): RtStream =>
    mapChunksSync(streamOf(self), (chunk) => {
      const out: Array<unknown> = [];
      for (let i = 0; i < chunk.length; i++) {
        const res = f(chunk[i]);
        if (res._tag === "Success") out.push(res.success);
      }
      return out;
    });

export const filterEffect =
  (p: (a: unknown) => unknown) =>
  (self: RtStream): RtStream =>
    onChannel(self, (c) => channelFilterArray(c, p, false));

export const filterMapEffect =
  (f: (a: unknown) => unknown) =>
  (self: RtStream): RtStream =>
    onChannel(self, (c) => channelFilterArray(c, f, true));

// ---------------------------------------------------------------------------
// Time transforms: debounce, throttle, throttleEffect, buffer, bufferChunks
// ---------------------------------------------------------------------------

interface DebounceState {
  lastArr: ReadonlyArray<unknown> | undefined;
  ended: boolean;
  cause: Cause | undefined;
  emitAt: number;
  readonly pullLatch: Latch;
  readonly emitLatch: Latch;
  readonly endLatch: Latch;
}

function* debounceProducer(up: Pull, ms: number, st: DebounceState): Run {
  const clk = clock();
  const exit = asExit(yield exitOf(() => debounceProducerLoop(up, ms, st, clk)));
  st.ended = true;
  if (exit.cause !== undefined) st.cause = exit.cause;
  st.emitAt = clk.millis();
  latchOpen(st.emitLatch);
  latchOpen(st.endLatch);
  return undefined;
}

function* debounceProducerLoop(
  up: Pull,
  ms: number,
  st: DebounceState,
  clk: ReturnType<typeof clock>,
): Run {
  for (;;) {
    yield latchAwait(st.pullLatch);
    const raw = up();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return undefined;
    st.lastArr = asChunk(item);
    st.emitAt = clk.millis() + ms;
    latchOpen(st.emitLatch);
  }
}

function* debouncePull(ms: number, st: DebounceState): Run {
  const clk = clock();
  const takeLast = (): Array<unknown> => {
    const arr = st.lastArr ?? [];
    st.lastArr = undefined;
    return [arr[arr.length - 1]];
  };
  if (st.ended) {
    if (st.lastArr !== undefined) return takeLast();
    if (st.cause !== undefined) return raise(st.cause);
    return DONE_UNIT;
  }
  latchOpen(st.pullLatch);
  yield latchAwait(st.emitLatch);
  for (;;) {
    const now = clk.millis();
    const wait = st.emitAt >= now ? Math.min(ms, st.emitAt - now) : ms;
    yield sleepOrOpen(fromMillis(wait), st.endLatch);
    if (clk.millis() < st.emitAt) continue;
    if (st.lastArr !== undefined) {
      latchClose(st.emitLatch);
      latchClose(st.pullLatch);
      return takeLast();
    }
    if (st.ended) {
      if (st.cause !== undefined) return raise(st.cause);
      return DONE_UNIT;
    }
  }
}

export const debounce =
  (d: Duration) =>
  (self: RtStream): RtStream => {
    const ms = durationHooks.millis(d);
    return streamTransformPull(streamOf(self), (up, scope) => {
      const st: DebounceState = {
        lastArr: undefined,
        ended: false,
        cause: undefined,
        emitAt: Infinity,
        pullLatch: new Latch(false),
        emitLatch: new Latch(false),
        endLatch: new Latch(false),
      };
      forkIn(scope, () => debounceProducer(up, ms, st));
      return () => debouncePull(ms, st);
    });
  };

interface ThrottleOptions {
  readonly cost: (chunk: ReadonlyArray<unknown>) => unknown;
  readonly units: number;
  readonly duration: Duration;
  readonly burst: Option<number>;
  readonly strategy: Option<Data>;
}

function* throttleEnforcePull(
  up: Pull,
  cost: (chunk: ReadonlyArray<unknown>) => unknown,
  units: number,
  durationMs: number,
  most: number,
  st: { tokens: number; timestamp: number },
): Run {
  const clk = clock();
  for (;;) {
    const raw = up();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return item;
    const chunk = asChunk(item);
    const wRaw = cost(chunk);
    const weight = asNumber(isStep(wRaw) ? yield wRaw : wRaw);
    const current = clk.millis();
    const sum = st.tokens + ((current - st.timestamp) / durationMs) * units;
    const available = sum >= 0 ? Math.min(sum, most) : most;
    if (weight <= available) {
      st.tokens = available - weight;
      st.timestamp = current;
      return chunk;
    }
  }
}

function* throttleShapePull(
  up: Pull,
  cost: (chunk: ReadonlyArray<unknown>) => unknown,
  units: number,
  durationMs: number,
  most: number,
  st: { tokens: number; timestamp: bigint },
): Run {
  const clk = clock();
  const raw = up();
  const item = isStep(raw) ? yield raw : raw;
  if (item instanceof Done) return item;
  const chunk = asChunk(item);
  const wRaw = cost(chunk);
  const weight = asNumber(isStep(wRaw) ? yield wRaw : wRaw);
  const current = clk.monotonic();
  const elapsed = Number(current - st.timestamp) / 1_000_000;
  const remaining = Math.min(st.tokens + (elapsed / durationMs) * units, most) - weight;
  const delay = (-remaining / units) * durationMs;
  if (remaining < 0 && delay > 0) yield sleep(fromMillis(delay));
  st.tokens = remaining;
  st.timestamp = current;
  return chunk;
}

const makeThrottle = (options: ThrottleOptions, self: RtStream): RtStream => {
  const units = options.units;
  const durationMs = durationHooks.millis(options.duration);
  const burst = options.burst._tag === "Some" ? options.burst.value : 0;
  const enforce =
    options.strategy._tag !== "Some" || constructorName(options.strategy.value._tag) !== "Shape";
  const most = units + burst < 0 ? Infinity : units + burst;
  if (enforce) {
    return streamTransformPull(streamOf(self), (up) => {
      const st = { tokens: units, timestamp: clock().millis() };
      return () => throttleEnforcePull(up, options.cost, units, durationMs, most, st);
    });
  }
  return streamTransformPull(streamOf(self), (up) => {
    const st = { tokens: units, timestamp: clock().monotonic() };
    return () => throttleShapePull(up, options.cost, units, durationMs, most, st);
  });
};

export const flickThrottle =
  (options: ThrottleOptions) =>
  (self: RtStream): RtStream =>
    makeThrottle(options, self);

export const flickThrottleEffect = flickThrottle;

export const flickBuffer =
  (options: BufferOptions) =>
  (self: RtStream): RtStream =>
    onChannel(self, (c) => channelBuffer(c, options, true));

export const flickBufferArray =
  (options: BufferOptions) =>
  (self: RtStream): RtStream =>
    onChannel(self, (c) => channelBuffer(c, options, false));
