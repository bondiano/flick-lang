// Sink constructors and consumers (folds, reductions, takes, forEach,
// queues, writable streams), plus re-exports from `sink_combinators.ts`.
import { type Result, none, some } from "../../core/data.ts";
import { fail, raise } from "../cause.ts";
import { type Run, Suspend, chunkShouldYield, yieldNow } from "../fiber.ts";
import { type Failure } from "../outcome.ts";
import { type Owner, inside } from "../owner.ts";
import { type Queue, end as endQueue, offerAll as queueOfferAll } from "../effect/Queue.ts";
import {
  Done,
  type Pull,
  RtSink,
  RtStream,
  asChunk,
  asNumber,
  asOption,
  asPair,
  asResult,
  fromTransform,
  isStep,
  sinkEnd,
  sinkOf,
} from "./pull.ts";
import {
  type WritableStreamOptions,
  fromWritableStream as channelFromWritableStream,
} from "./channel_sources.ts";
import { sinkMapEnd, toSinkEnd, withDuration } from "./sink_combinators.ts";

export {
  as,
  catch,
  ensuring,
  flatMap,
  flickCatchCause,
  flickFromChannel,
  flickMapEffectEnd,
  flickMapEnd,
  flickOnExit,
  flickToChannel,
  ignoreLeftover,
  map,
  mapEffect,
  mapError,
  mapInput,
  mapInputArray,
  mapInputArrayEffect,
  mapInputEffect,
  mapLeftover,
  orElse,
  provideService,
  sinkFromChannel,
  sinkToChannel,
  summarized,
  unwrap,
  withDuration,
} from "./sink_combinators.ts";

// ---------------------------------------------------------------------------
// Internal consumer loops
// ---------------------------------------------------------------------------

const restAfter = (arr: ReadonlyArray<unknown>, idx: number): ReadonlyArray<unknown> | undefined =>
  idx + 1 < arr.length ? arr.slice(idx + 1) : undefined;

function* drainSinkLoop(upstream: Pull): Run {
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = upstream();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return sinkEnd(undefined);
  }
}

function* foldSinkLoop(
  upstream: Pull,
  initial: () => unknown,
  cont: (s: unknown) => boolean,
  f: (s: unknown, x: unknown) => unknown,
  checkInitial: boolean,
): Run {
  let state = initial();
  if (checkInitial && !cont(state)) return sinkEnd(state);
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = upstream();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return sinkEnd(state);
    const arr = asChunk(item);
    for (let i = 0; i < arr.length; i++) {
      const next = f(state, arr[i]);
      state = isStep(next) ? yield next : next;
      if (!cont(state)) return sinkEnd(state, restAfter(arr, i));
    }
  }
}

function* foldArraySinkLoop(
  upstream: Pull,
  initial: () => unknown,
  cont: (s: unknown) => boolean,
  f: (s: unknown, chunk: ReadonlyArray<unknown>) => unknown,
  checkInitial: boolean,
): Run {
  let state = initial();
  if (checkInitial && !cont(state)) return sinkEnd(state);
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = upstream();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return sinkEnd(state);
    const next = f(state, asChunk(item));
    state = isStep(next) ? yield next : next;
    if (!cont(state)) return sinkEnd(state);
  }
}

function* takeSinkLoop(upstream: Pull, count: number): Run {
  const taken: Array<unknown> = [];
  if (count <= 0) return sinkEnd(taken);
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = upstream();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return sinkEnd(taken);
    const arr = asChunk(item);
    if (taken.length + arr.length <= count) {
      for (let i = 0; i < arr.length; i++) taken.push(arr[i]);
      if (taken.length === count) return sinkEnd(taken);
      continue;
    }
    for (let i = 0; i < arr.length; i++) {
      taken.push(arr[i]);
      if (taken.length === count) return sinkEnd(taken, restAfter(arr, i));
    }
  }
}

function* takeWhileSinkLoop(
  upstream: Pull,
  pred: (x: unknown) => unknown,
  isResult: boolean,
  inclusive: boolean,
): Run {
  const out: Array<unknown> = [];
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = upstream();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return sinkEnd(out);
    const arr = asChunk(item);
    for (let i = 0; i < arr.length; i++) {
      const x = arr[i];
      const r = pred(x);
      const v = isStep(r) ? yield r : r;
      let ok = false;
      let val = x;
      if (isResult) {
        const res = asResult(v);
        if (res._tag === "Success") {
          ok = true;
          val = res.success;
        }
      } else {
        ok = v === true;
      }
      if (ok || inclusive) out.push(val);
      if (ok === inclusive) return sinkEnd(out, restAfter(arr, i));
    }
  }
}

function* forEachSinkLoop(
  upstream: Pull,
  f: (x: unknown) => unknown,
  whileMode: boolean,
): Run {
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = upstream();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return sinkEnd(undefined);
    const arr = asChunk(item);
    for (let i = 0; i < arr.length; i++) {
      const r = f(arr[i]);
      const v = isStep(r) ? yield r : r;
      if (whileMode && v !== true) return sinkEnd(undefined);
    }
  }
}

function* forEachArraySinkLoop(
  upstream: Pull,
  f: (chunk: ReadonlyArray<unknown>) => unknown,
  whileMode: boolean,
): Run {
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = upstream();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return sinkEnd(undefined);
    const r = f(asChunk(item));
    const v = isStep(r) ? yield r : r;
    if (whileMode && v !== true) return sinkEnd(undefined);
  }
}

function* fromQueueSinkLoop(upstream: Pull, q: Queue): Run {
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = upstream();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) break;
    yield queueOfferAll(asChunk(item))(q);
  }
  endQueue(q);
  return sinkEnd(undefined);
}

function* makeSinkStep(
  f: (input: RtStream) => unknown,
  upstream: Pull,
  scope: Owner,
): Run {
  const input = new RtStream(fromTransform(() => upstream));
  const res = yield inside(scope, () => f(input));
  return sinkEnd(res);
}

function* effectSinkStep(task: () => unknown): Run {
  const res = task();
  return sinkEnd(isStep(res) ? yield res : res);
}

function* effectEndSinkStep(task: () => unknown): Run {
  const res = task();
  return toSinkEnd(isStep(res) ? yield res : res);
}

function* findEffectStep(
  f: (x: unknown) => unknown,
  acc: unknown,
  x: unknown,
): Run {
  const r = f(x);
  return (isStep(r) ? yield r : r) === true ? some(x) : acc;
}

function* foldUntilStep(
  f: (s: unknown, x: unknown) => unknown,
  state: unknown,
  x: unknown,
): Run {
  const [acc, n] = asPair(state);
  const r = f(acc, x);
  return [isStep(r) ? yield r : r, (asNumber(n) + 1) | 0] as const;
}

function* writableSinkStep(options: WritableStreamOptions, upstream: Pull, scope: Owner): Run {
  const ch = channelFromWritableStream(options);
  const pull = ch.transform(upstream, scope);
  for (;;) {
    const raw = pull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return sinkEnd(undefined);
  }
}

const alwaysTrue = (): boolean => true;
const isNoneVal = (s: unknown): boolean => asOption(s)._tag === "None";

// ---------------------------------------------------------------------------
// Exported constructors and consumer bindings
// ---------------------------------------------------------------------------

export const flickMake = (f: (input: RtStream) => unknown): RtSink =>
  new RtSink((upstream, scope) => makeSinkStep(f, upstream, scope));

export const fromWritableStream = (options: WritableStreamOptions): RtSink =>
  new RtSink((upstream, scope) => writableSinkStep(options, upstream, scope));

export const flickFromEffectEnd = (task: () => unknown): RtSink =>
  new RtSink(() => effectEndSinkStep(task));

export const fromEffect = (task: () => unknown): RtSink =>
  new RtSink(() => effectSinkStep(task));

export const fromQueue = (q: Queue): RtSink =>
  new RtSink((upstream) => fromQueueSinkLoop(upstream, q));

export const succeed = (a: unknown): RtSink => new RtSink(() => sinkEnd(a));

export const sync = (f: (unit: undefined) => unknown): RtSink =>
  new RtSink(() => sinkEnd(f(undefined)));

export const suspend = (f: (unit: undefined) => RtSink): RtSink =>
  new RtSink((upstream, scope) => sinkOf(f(undefined)).transform(upstream, scope));

const failSink = (err: unknown): RtSink => new RtSink(() => raise(fail(err)));
export { failSink as fail };

export const failSync = (f: (unit: undefined) => unknown): RtSink =>
  new RtSink(() => raise(fail(f(undefined))));

export const flickFailCause = (failure: Failure): RtSink =>
  new RtSink(() => raise(failure.cause));

export const flickFailCauseSync = (f: (unit: undefined) => Failure): RtSink =>
  new RtSink(() => raise(f(undefined).cause));

export const never: RtSink = /*#__PURE__*/ new RtSink(() => new Suspend(() => undefined));

export const drain: RtSink = /*#__PURE__*/ new RtSink((upstream) => drainSinkLoop(upstream));

export const timed: RtSink = /*#__PURE__*/ sinkMapEnd(withDuration(drain), (end) =>
  sinkEnd(asPair(end.value)[1], end.leftover),
);

export const fold = (
  initial: (unit: undefined) => unknown,
  cont: (s: unknown) => boolean,
  f: (s: unknown, x: unknown) => unknown,
): RtSink =>
  new RtSink((upstream) => foldSinkLoop(upstream, () => initial(undefined), cont, f, false));

export const foldArray = (
  initial: (unit: undefined) => unknown,
  cont: (s: unknown) => boolean,
  f: (s: unknown, chunk: ReadonlyArray<unknown>) => unknown,
): RtSink =>
  new RtSink((upstream) => foldArraySinkLoop(upstream, () => initial(undefined), cont, f, false));

export const foldUntil = (
  initial: (unit: undefined) => unknown,
  maxCount: number,
  f: (s: unknown, x: unknown) => unknown,
): RtSink => {
  const count = maxCount | 0;
  if (count <= 0) return sync(initial);
  const folded = new RtSink((upstream) =>
    foldSinkLoop(
      upstream,
      () => [initial(undefined), 0] as const,
      (s) => asNumber(asPair(s)[1]) < count,
      (s, x) => foldUntilStep(f, s, x),
      false,
    ),
  );
  return sinkMapEnd(folded, (end) => sinkEnd(asPair(end.value)[0], end.leftover));
};

export const every = (f: (x: unknown) => boolean): RtSink =>
  new RtSink((upstream) =>
    foldSinkLoop(
      upstream,
      () => true,
      (s) => s === true,
      (_s, x) => f(x),
      false,
    ),
  );

const someSink = (f: (x: unknown) => boolean): RtSink =>
  new RtSink((upstream) =>
    foldSinkLoop(
      upstream,
      () => false,
      (s) => s !== true,
      (_s, x) => f(x),
      false,
    ),
  );
export { someSink as some };

export const take = (n: number): RtSink =>
  new RtSink((upstream) => takeSinkLoop(upstream, Math.max(0, n | 0)));

export const reduceWhile = (
  initial: (unit: undefined) => unknown,
  pred: (s: unknown) => boolean,
  f: (s: unknown, x: unknown) => unknown,
): RtSink =>
  new RtSink((upstream) => foldSinkLoop(upstream, () => initial(undefined), pred, f, true));

export const reduceWhileEffect = reduceWhile;

export const reduceWhileArray = (
  initial: (unit: undefined) => unknown,
  pred: (s: unknown) => boolean,
  f: (s: unknown, chunk: ReadonlyArray<unknown>) => unknown,
): RtSink =>
  new RtSink((upstream) => foldArraySinkLoop(upstream, () => initial(undefined), pred, f, true));

export const reduceWhileArrayEffect = reduceWhileArray;

export const reduce = (
  initial: (unit: undefined) => unknown,
  f: (s: unknown, x: unknown) => unknown,
): RtSink =>
  new RtSink((upstream) =>
    foldArraySinkLoop(
      upstream,
      () => initial(undefined),
      alwaysTrue,
      (s, chunk) => {
        let acc = s;
        for (let i = 0; i < chunk.length; i++) acc = f(acc, chunk[i]);
        return acc;
      },
      false,
    ),
  );

export const reduceArray = (
  initial: (unit: undefined) => unknown,
  f: (s: unknown, chunk: ReadonlyArray<unknown>) => unknown,
): RtSink =>
  new RtSink((upstream) => foldArraySinkLoop(upstream, () => initial(undefined), alwaysTrue, f, false));

export const reduceEffect = (
  initial: (unit: undefined) => unknown,
  f: (s: unknown, x: unknown) => unknown,
): RtSink =>
  new RtSink((upstream) => foldSinkLoop(upstream, () => initial(undefined), alwaysTrue, f, true));

export const head = (): RtSink =>
  new RtSink((upstream) =>
    foldSinkLoop(upstream, () => none, isNoneVal, (_s, x) => some(x), true),
  );

export const last = (): RtSink =>
  new RtSink((upstream) =>
    foldArraySinkLoop(
      upstream,
      () => none,
      alwaysTrue,
      (_s, chunk) => (chunk.length > 0 ? some(chunk[chunk.length - 1]) : none),
      false,
    ),
  );

export const find = (f: (x: unknown) => boolean): RtSink =>
  new RtSink((upstream) =>
    foldSinkLoop(upstream, () => none, isNoneVal, (acc, x) => (f(x) ? some(x) : acc), true),
  );

export const findEffect = (f: (x: unknown) => unknown): RtSink =>
  new RtSink((upstream) =>
    foldSinkLoop(upstream, () => none, isNoneVal, (acc, x) => findEffectStep(f, acc, x), true),
  );

export const sum: RtSink = /*#__PURE__*/ new RtSink((upstream) =>
  foldArraySinkLoop(
    upstream,
    () => 0,
    alwaysTrue,
    (s, chunk) => {
      let total = asNumber(s);
      for (let i = 0; i < chunk.length; i++) total += asNumber(chunk[i]);
      return total;
    },
    false,
  ),
);

export const count: RtSink = /*#__PURE__*/ new RtSink((upstream) =>
  foldArraySinkLoop(
    upstream,
    () => 0,
    alwaysTrue,
    (s, chunk) => (asNumber(s) + chunk.length) | 0,
    false,
  ),
);

export const collect = (): RtSink =>
  new RtSink((upstream) =>
    foldArraySinkLoop(
      upstream,
      () => [] as Array<unknown>,
      alwaysTrue,
      (s, chunk) => {
        const out: Array<unknown> = Array.isArray(s) ? s : [];
        for (let i = 0; i < chunk.length; i++) out.push(chunk[i]);
        return out;
      },
      false,
    ),
  );

export const takeWhile = (f: (x: unknown) => boolean): RtSink =>
  new RtSink((upstream) => takeWhileSinkLoop(upstream, f, false, false));

export const takeWhileFilter = (f: (x: unknown) => Result<unknown, unknown>): RtSink =>
  new RtSink((upstream) => takeWhileSinkLoop(upstream, f, true, false));

export const takeWhileEffect = (f: (x: unknown) => unknown): RtSink =>
  new RtSink((upstream) => takeWhileSinkLoop(upstream, f, false, false));

export const takeWhileFilterEffect = (f: (x: unknown) => unknown): RtSink =>
  new RtSink((upstream) => takeWhileSinkLoop(upstream, f, true, false));

export const takeUntil = (f: (x: unknown) => boolean): RtSink =>
  new RtSink((upstream) => takeWhileSinkLoop(upstream, f, false, true));

export const takeUntilEffect = (f: (x: unknown) => unknown): RtSink =>
  new RtSink((upstream) => takeWhileSinkLoop(upstream, f, false, true));

export const forEach = (f: (x: unknown) => unknown): RtSink =>
  new RtSink((upstream) => forEachSinkLoop(upstream, f, false));

export const forEachArray = (f: (chunk: ReadonlyArray<unknown>) => unknown): RtSink =>
  new RtSink((upstream) => forEachArraySinkLoop(upstream, f, false));

export const forEachWhile = (f: (x: unknown) => unknown): RtSink =>
  new RtSink((upstream) => forEachSinkLoop(upstream, f, true));

export const forEachWhileArray = (f: (chunk: ReadonlyArray<unknown>) => unknown): RtSink =>
  new RtSink((upstream) => forEachArraySinkLoop(upstream, f, true));
