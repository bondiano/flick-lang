// Stream combining, merging, racing, interleaving, zipping, and re-exports of
// control (`stream_control.ts`), fan-out (`stream_fanout.ts`), and sink/channel
// (`stream_sinks.ts`) combinators.
import { type Data, type Option, err, none, ok, some } from "../../core/data.ts";
import { die, raise, succeeded } from "../cause.ts";
import { raceAllFirst } from "../concurrency.ts";
import { type Run, asExit, awaitFiber, currentFiber, exitOf } from "../fiber.ts";
import type { Owner } from "../owner.ts";
import { Latch, await as latchAwait, open as latchOpen } from "../effect/Latch.ts";
import {
  type Channel,
  DEFAULT_CHUNK_SIZE,
  DONE_UNIT,
  Done,
  type Pull,
  RtStream,
  asChunk,
  asPair,
  closeScopeExit,
  concurrencyOf,
  forkScope,
  fromPull,
  fromTransform,
  fromTransformBracket,
  haltStrategyOf,
  isStep,
  runDrainChannel,
  streamOf,
  toPullScoped,
  transformPull,
} from "./pull.ts";
import { channelDrain, channelFlattenArray, channelFromArray, channelMap } from "./channel_core.ts";
import { channelInterruptWhen, channelMerge, channelMergeAll } from "./channel_merge.ts";
import { map } from "./stream_basic.ts";
import {
  chunkStream,
  onChannel,
  streamEmpty,
  streamFlatMap,
  streamFromPull,
  streamSuspend,
  streamTransformPull,
} from "./stream_core.ts";
import { ScopeFibers, streamConcat, streamMapAccumArray } from "./stream_slice.ts";

export * from "./stream_control.ts";
export * from "./stream_fanout.ts";
export * from "./stream_sinks.ts";

// ---------------------------------------------------------------------------
// Combining, Merging, Racing, and Interleaving
// ---------------------------------------------------------------------------

export const concat =
  (that: RtStream) =>
  (self: RtStream): RtStream =>
    streamConcat(streamOf(self), streamOf(that));

export const prepend =
  (values: ReadonlyArray<unknown>) =>
  (self: RtStream): RtStream =>
    streamConcat(chunkStream(values), streamOf(self));

export const flatMap =
  (f: (a: unknown) => RtStream) =>
  (self: RtStream): RtStream =>
    streamFlatMap(streamOf(self), f);

interface InnerOptions {
  readonly concurrency: Option<number>;
  readonly bufferSize: Option<number>;
}

const streamFlatMapPar = (
  self: RtStream,
  f: (a: unknown) => RtStream,
  options: InnerOptions,
): RtStream => {
  const n = concurrencyOf(options.concurrency);
  if (n <= 1) return streamFlatMap(self, f);
  const bufferSize = options.bufferSize._tag === "Some" ? options.bufferSize.value : 16;
  const inner = channelMap(channelFlattenArray(self.ch), (a) => streamOf(f(a)).ch);
  return new RtStream(channelMergeAll(inner, n, bufferSize, false));
};

export const flickFlatMapPar =
  (options: InnerOptions, f: (a: unknown) => RtStream) =>
  (self: RtStream): RtStream =>
    streamFlatMapPar(streamOf(self), f, options);

export const switchMap =
  (f: (a: unknown) => RtStream) =>
  (self: RtStream): RtStream => {
    const inner = channelMap(channelFlattenArray(streamOf(self).ch), (a) => streamOf(f(a)).ch);
    return new RtStream(channelMergeAll(inner, 1, 16, true));
  };

export const flatten = (self: RtStream): RtStream => streamFlatMap(streamOf(self), (s) => streamOf(s));
export const flattenArray = (self: RtStream): RtStream => onChannel(self, channelFlattenArray);
export const flattenIterable = (self: RtStream): RtStream =>
  streamFlatMap(streamOf(self), (xs) => chunkStream(asChunk(xs)));
export const drain = (self: RtStream): RtStream => onChannel(self, channelDrain);

function* mergeEffectDrainTask(task: () => unknown): Run {
  const res = task();
  if (isStep(res)) yield res;
  return DONE_UNIT;
}

const streamMergeEffect = (self: RtStream, task: () => unknown): RtStream => {
  const drained = fromPull(() => () => mergeEffectDrainTask(task));
  return new RtStream(channelMerge(self.ch, drained, "left"));
};

export const mergeEffect =
  (task: () => unknown) =>
  (self: RtStream): RtStream =>
    streamMergeEffect(streamOf(self), task);

export const drainFork =
  (that: RtStream) =>
  (self: RtStream): RtStream =>
    streamMergeEffect(streamOf(self), () => runDrainChannel(streamOf(that).ch));

export const mergeLeft =
  (right: RtStream) =>
  (self: RtStream): RtStream =>
    streamMergeEffect(streamOf(self), () => runDrainChannel(streamOf(right).ch));

export const mergeRight =
  (right: RtStream) =>
  (self: RtStream): RtStream =>
    streamMergeEffect(streamOf(right), () => runDrainChannel(streamOf(self).ch));

export const merge =
  (that: RtStream) =>
  (self: RtStream): RtStream =>
    new RtStream(channelMerge(streamOf(self).ch, streamOf(that).ch, "both"));

export const flickMergeWith =
  (strategy: Data, that: RtStream) =>
  (self: RtStream): RtStream =>
    new RtStream(channelMerge(streamOf(self).ch, streamOf(that).ch, haltStrategyOf(strategy)));

export const mergeResult =
  (that: RtStream) =>
  (self: RtStream): RtStream =>
    merge(map((b) => err(b))(that))(map((a) => ok(a))(self));

export const flickMergeAll =
  (options: InnerOptions) =>
  (streams: ReadonlyArray<RtStream>): RtStream =>
    streamFlatMapPar(chunkStream(streams), (inner) => streamOf(inner), options);

export const crossWith =
  (right: RtStream, f: (a: unknown, b: unknown) => unknown) =>
  (self: RtStream): RtStream =>
    streamFlatMap(streamOf(self), (l) => map((r) => f(l, r))(right));

export const cross =
  (right: RtStream) =>
  (self: RtStream): RtStream =>
    crossWith(right, (l, r) => [l, r])(self);

// Race & RaceAll
interface RaceState {
  winner: Pull | undefined;
}

function* raceCandidate(
  s: RtStream,
  scope: Owner,
  st: RaceState,
): Run {
  const childScope = forkScope(scope);
  let pull: Pull | undefined;
  const exit = asExit(
    yield exitOf(() => {
      pull = toPullScoped(s.ch, childScope);
      return pull();
    }),
  );
  const fiber = currentFiber();
  const depth = fiber.mask;
  fiber.mask = depth + 1;
  try {
    if (exit.cause === undefined && !(exit.value instanceof Done)) {
      const first = st.winner === undefined;
      if (first) st.winner = pull;
      else yield closeScopeExit(childScope, succeeded(undefined));
      return exit.value;
    }
    if (exit.cause === undefined && exit.value instanceof Done) {
      const first = st.winner === undefined;
      if (first) st.winner = pull;
      yield closeScopeExit(childScope, succeeded(exit.value.value));
      return exit.value;
    }
    yield closeScopeExit(childScope, exit);
    return raise(exit.cause ?? die("race failed"));
  } finally {
    fiber.mask = depth;
  }
}

function* raceFirstPull(streams: ReadonlyArray<RtStream>, scope: Owner, st: RaceState): Run {
  if (streams.length === 0) return DONE_UNIT;
  const tasks = streams.map((s) => () => raceCandidate(s, scope, st));
  return yield raceAllFirst(tasks);
}

export const raceAll = (...streams: ReadonlyArray<RtStream>): RtStream =>
  new RtStream(
    fromTransform((_upstream, scope) => {
      const st: RaceState = { winner: undefined };
      const list = streams.map(streamOf);
      return () => (st.winner !== undefined ? st.winner() : raceFirstPull(list, scope, st));
    }),
  );

const raceStream =
  (that: RtStream) =>
  (self: RtStream): RtStream =>
    raceAll(self, that);
export { raceStream as race };

// Interleave
const ALTERNATING: RtStream = /*#__PURE__*/ streamFromPull(() => {
  const chunk: Array<boolean> = [];
  for (let i = 0; i < DEFAULT_CHUNK_SIZE; i++) chunk.push(i % 2 === 0);
  return () => chunk;
});

function* interleavePull(
  pullDecider: Pull,
  pullLeft: Pull,
  pullRight: Pull,
  st: { leftDone: boolean; rightDone: boolean },
): Run {
  for (;;) {
    if (st.leftDone && st.rightDone) return DONE_UNIT;
    const rawD = pullDecider();
    const d = isStep(rawD) ? yield rawD : rawD;
    if (d instanceof Done) return DONE_UNIT;
    const chooseLeft = d === true;
    if ((chooseLeft && st.leftDone) || (!chooseLeft && st.rightDone)) continue;
    const raw = chooseLeft ? pullLeft() : pullRight();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) {
      if (chooseLeft) st.leftDone = true;
      else st.rightDone = true;
      continue;
    }
    return [item];
  }
}

export const interleaveWith =
  (that: RtStream, decider: RtStream) =>
  (self: RtStream): RtStream =>
    new RtStream(
      fromTransform((upstream, scope) => {
        const pullDecider = channelFlattenArray(streamOf(decider).ch).transform(upstream, scope);
        const pullLeft = channelFlattenArray(streamOf(self).ch).transform(upstream, scope);
        const pullRight = channelFlattenArray(streamOf(that).ch).transform(upstream, scope);
        const st = { leftDone: false, rightDone: false };
        return () => interleavePull(pullDecider, pullLeft, pullRight, st);
      }),
    );

export const interleave =
  (that: RtStream) =>
  (self: RtStream): RtStream =>
    interleaveWith(that, ALTERNATING)(self);

// ---------------------------------------------------------------------------
// Zipping
// ---------------------------------------------------------------------------

function* joinTwoPulls(fibers: ScopeFibers, left: Pull, right: Pull): Run {
  const lf = fibers.fork(() => left());
  const rf = fibers.fork(() => right());
  const le = asExit(yield awaitFiber(lf));
  if (le.cause !== undefined) {
    rf.interrupt(currentFiber().id);
    yield awaitFiber(rf);
    return raise(le.cause);
  }
  const re = asExit(yield awaitFiber(rf));
  if (re.cause !== undefined) return raise(re.cause);
  return [le.value, re.value] as const;
}

function* zipWithArrayPull(
  pullLeft: Pull,
  pullRight: Pull,
  fibers: ScopeFibers,
  f: (l: ReadonlyArray<unknown>, r: ReadonlyArray<unknown>) => readonly [ReadonlyArray<unknown>, ReadonlyArray<unknown>, ReadonlyArray<unknown>],
  st: { left: ReadonlyArray<unknown> | undefined; right: ReadonlyArray<unknown> | undefined },
): Run {
  let l: ReadonlyArray<unknown>;
  let r: ReadonlyArray<unknown>;
  if (st.left !== undefined) {
    l = st.left;
    const rawR = pullRight();
    const itemR = isStep(rawR) ? yield rawR : rawR;
    if (itemR instanceof Done) return itemR;
    r = asChunk(itemR);
  } else if (st.right !== undefined) {
    const rawL = pullLeft();
    const itemL = isStep(rawL) ? yield rawL : rawL;
    if (itemL instanceof Done) return itemL;
    l = asChunk(itemL);
    r = st.right;
  } else {
    const rawL = pullLeft();
    const rawR = pullRight();
    if (!isStep(rawL) && !isStep(rawR)) {
      if (rawL instanceof Done) return rawL;
      if (rawR instanceof Done) return rawR;
      l = asChunk(rawL);
      r = asChunk(rawR);
    } else {
      const [lv, rv] = asPair(yield joinTwoPulls(
        fibers,
        () => rawL,
        () => rawR,
      ));
      if (lv instanceof Done) return lv;
      if (rv instanceof Done) return rv;
      l = asChunk(lv);
      r = asChunk(rv);
    }
  }
  const [out, leftRem, rightRem] = f(l, r);
  st.left = leftRem.length > 0 ? leftRem : undefined;
  st.right = leftRem.length === 0 && rightRem.length > 0 ? rightRem : undefined;
  return out;
}

const streamZipWithArray = (
  left: RtStream,
  right: RtStream,
  f: (l: ReadonlyArray<unknown>, r: ReadonlyArray<unknown>) => readonly [ReadonlyArray<unknown>, ReadonlyArray<unknown>, ReadonlyArray<unknown>],
): RtStream =>
  new RtStream(
    fromTransformBracket((_upstream, scope, forked) => {
      const pullLeft = toPullScoped(left.ch, scope);
      const pullRight = toPullScoped(right.ch, scope);
      const fibers = new ScopeFibers(forked);
      const st = {
        left: undefined as ReadonlyArray<unknown> | undefined,
        right: undefined as ReadonlyArray<unknown> | undefined,
      };
      return () => zipWithArrayPull(pullLeft, pullRight, fibers, f, st);
    }),
  );

const zipArraysBy =
  (f: (a: unknown, b: unknown) => unknown) =>
  (l: ReadonlyArray<unknown>, r: ReadonlyArray<unknown>) => {
    const n = Math.min(l.length, r.length);
    const out: Array<unknown> = [];
    for (let i = 0; i < n; i++) out.push(f(l[i], r[i]));
    return [out, l.slice(n), r.slice(n)] as const;
  };

export const zipWith =
  (that: RtStream, f: (a: unknown, b: unknown) => unknown) =>
  (self: RtStream): RtStream =>
    streamZipWithArray(streamOf(self), streamOf(that), zipArraysBy(f));

export const zip =
  (that: RtStream) =>
  (self: RtStream): RtStream =>
    streamZipWithArray(streamOf(self), streamOf(that), zipArraysBy((a, b) => [a, b]));

export const zipFlatten =
  (that: RtStream) =>
  (self: RtStream): RtStream =>
    streamZipWithArray(
      streamOf(self),
      streamOf(that),
      zipArraysBy((a, b) => [...asChunk(a), b]),
    );

export const zipWithArray =
  (
    that: RtStream,
    f: (
      l: ReadonlyArray<unknown>,
      r: ReadonlyArray<unknown>,
    ) => readonly [ReadonlyArray<unknown>, ReadonlyArray<unknown>, ReadonlyArray<unknown>],
  ) =>
  (self: RtStream): RtStream =>
    streamZipWithArray(streamOf(self), streamOf(that), f);

export const zipLeft =
  (right: RtStream) =>
  (self: RtStream): RtStream =>
    streamZipWithArray(streamOf(self), streamOf(right), (l, r) => {
      const n = Math.min(l.length, r.length);
      return [l.slice(0, n), l.slice(n), r.slice(n)] as const;
    });

export const zipRight =
  (right: RtStream) =>
  (self: RtStream): RtStream =>
    streamZipWithArray(streamOf(self), streamOf(right), (l, r) => {
      const n = Math.min(l.length, r.length);
      return [r.slice(0, n), l.slice(n), r.slice(n)] as const;
    });

export const zipWithIndex = (self: RtStream): RtStream =>
  streamTransformPull(streamOf(self), (up) => {
    let idx = 0;
    const tagChunk = (chunk: ReadonlyArray<unknown>): Array<unknown> => {
      const out: Array<unknown> = [];
      for (let i = 0; i < chunk.length; i++) {
        out.push([chunk[i], idx | 0]);
        idx = (idx + 1) | 0;
      }
      return out;
    };
    return () => {
      const raw = up();
      if (isStep(raw)) return zipIndexAsync(raw, tagChunk);
      if (raw instanceof Done) return raw;
      return tagChunk(asChunk(raw));
    };
  });

function* zipIndexAsync(first: unknown, tagChunk: (c: ReadonlyArray<unknown>) => Array<unknown>): Run {
  const item = yield first;
  if (item instanceof Done) return item;
  return tagChunk(asChunk(item));
}

export const zipWithNext = (self: RtStream): RtStream =>
  streamMapAccumArray(
    streamOf(self),
    (): Option<unknown> => none,
    (acc, chunk) => {
      let cur = acc;
      let i = 0;
      if (cur._tag === "None") {
        cur = some(chunk[0]);
        i = 1;
      }
      const pairs: Array<unknown> = [];
      for (; i < chunk.length; i++) {
        const prev = cur._tag === "Some" ? cur.value : undefined;
        cur = some(chunk[i]);
        pairs.push([prev, cur]);
      }
      return [cur, pairs];
    },
    (cur) => (cur._tag === "Some" ? [[cur.value, none]] : undefined),
  );

export const zipWithPrevious = (self: RtStream): RtStream =>
  streamMapAccumArray(
    streamOf(self),
    (): Option<unknown> => none,
    (acc, chunk) => {
      let cur = acc;
      const pairs: Array<unknown> = [];
      for (let i = 0; i < chunk.length; i++) {
        const a = chunk[i];
        pairs.push([cur, a]);
        cur = some(a);
      }
      return [cur, pairs];
    },
  );

export const zipWithPreviousAndNext = (self: RtStream): RtStream =>
  streamMapAccumArray(
    streamOf(self),
    (): { prev: Option<unknown>; current: Option<unknown> } => ({ prev: none, current: none }),
    (acc, chunk) => {
      let i = 0;
      let currentVal: unknown;
      if (acc.current._tag === "None") {
        currentVal = chunk[0];
        acc.current = some(currentVal);
        i = 1;
      } else {
        currentVal = acc.current.value;
      }
      const triples: Array<unknown> = [];
      for (; i < chunk.length; i++) {
        acc.current = some(chunk[i]);
        triples.push([acc.prev, currentVal, acc.current]);
        acc.prev = some(currentVal);
        currentVal = chunk[i];
      }
      return [acc, triples];
    },
    (acc) => (acc.current._tag === "Some" ? [[acc.prev, acc.current.value, none]] : undefined),
  );

// ZipLatestAll
const SKIP_LATEST: unique symbol = Symbol("SKIP_LATEST");

function* zipLatestElem(
  i: number,
  total: number,
  latest: Array<unknown>,
  emitted: Set<number>,
  ready: Latch,
  a: unknown,
): Run {
  latest[i] = a;
  if (!emitted.has(i)) {
    emitted.add(i);
    if (emitted.size < total) {
      yield latchAwait(ready);
      return SKIP_LATEST;
    }
    const out = [...latest];
    latchOpen(ready);
    return [out];
  }
  return [[...latest]];
}

function* zipLatestKeepPull(pull: Pull): Run {
  for (;;) {
    const raw = pull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return item;
    if (item !== SKIP_LATEST) return item;
  }
}

export const zipLatestAll = (...streams: ReadonlyArray<RtStream>): RtStream => {
  const list = streams.map(streamOf);
  if (list.length === 0) return streamEmpty;
  return streamSuspend(() => {
    const latest: Array<unknown> = Array.from({ length: list.length });
    const emitted = new Set<number>();
    const ready = new Latch(false);
    const emptyLatch = new Latch(false);
    const channels: Array<Channel> = list.map((s, i) => {
      const mapped = channelMap(channelFlattenArray(s.ch), (a) =>
        zipLatestElem(i, list.length, latest, emitted, ready, a),
      );
      const kept = transformPull(mapped, (p) => () => zipLatestKeepPull(p));
      return transformPull(kept, (p) => () => zipLatestDoneCheck(p, i, emitted, emptyLatch));
    });
    const merged = channelMergeAll(channelFromArray(channels), Infinity, 0, false);
    return new RtStream(channelInterruptWhen(merged, () => latchAwait(emptyLatch)));
  });
};

function* zipLatestDoneCheck(
  p: Pull,
  i: number,
  emitted: Set<number>,
  emptyLatch: Latch,
): Run {
  const raw = p();
  const item = isStep(raw) ? yield raw : raw;
  if (item instanceof Done && !emitted.has(i)) {
    latchOpen(emptyLatch);
  }
  return item;
}

export const zipLatest =
  (that: RtStream) =>
  (self: RtStream): RtStream =>
    zipLatestAll(self, that);

export const zipLatestWith =
  (that: RtStream, f: (a: unknown, b: unknown) => unknown) =>
  (self: RtStream): RtStream =>
    map((pair) => {
      const p = asChunk(pair);
      return f(p[0], p[1]);
    })(zipLatestAll(self, that));
