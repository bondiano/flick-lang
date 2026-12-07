// Stream chunking, windowing, splitting, grouping, and stateful transforms
// (mapAccum*, scan*, collect, accumulate, changes*, intersperse*).
import { equals } from "../../core/data.ts";
import { type Cause, causeOf, raise } from "../cause.ts";
import { type Run, asExit, exitOf } from "../fiber.ts";
import {
  DONE_UNIT,
  Done,
  type Pull,
  RtStream,
  asChunk,
  asPair,
  isStep,
  streamOf,
  transformPull,
} from "./pull.ts";
import { channelFlattenArray, channelMap, scan as channelScan } from "./channel_core.ts";
import { chunkStream, runCollect, streamEmpty, streamTransformPull } from "./stream_core.ts";
import { streamConcat, streamMapAccumArray } from "./stream_slice.ts";

// ---------------------------------------------------------------------------
// Chunks, Windows, Splitting, Grouping
// ---------------------------------------------------------------------------

export const chunks = (self: RtStream): RtStream =>
  new RtStream(channelMap(streamOf(self).ch, (chunk) => [chunk]));

interface RechunkState {
  chunk: Array<unknown>;
  current: ReadonlyArray<unknown> | undefined;
  index: number;
  ended: boolean;
}

function* rechunkAsync(up: Pull, first: unknown, target: number, st: RechunkState): Run {
  let item: unknown = yield first;
  for (;;) {
    if (item instanceof Done) {
      st.ended = true;
      if (st.chunk.length === 0) return item;
      const out = st.chunk;
      st.chunk = [];
      return out;
    }
    const arr = asChunk(item);
    if (st.chunk.length === 0 && arr.length === target) return arr;
    if (st.chunk.length + arr.length < target) {
      for (let i = 0; i < arr.length; i++) st.chunk.push(arr[i]);
      const raw = up();
      item = isStep(raw) ? yield raw : raw;
      continue;
    }
    st.current = arr;
    st.index = 0;
    while (st.index < st.current.length) {
      st.chunk.push(st.current[st.index++]);
      if (st.chunk.length === target) {
        const out = st.chunk;
        st.chunk = [];
        return out;
      }
    }
    st.current = undefined;
    st.index = 0;
    const raw = up();
    item = isStep(raw) ? yield raw : raw;
  }
}

export const rechunk =
  (size: number) =>
  (self: RtStream): RtStream => {
    const target = Math.max(1, size | 0);
    return streamTransformPull(streamOf(self), (up) => {
      const st: RechunkState = { chunk: [], current: undefined, index: 0, ended: false };
      return () => {
        if (st.ended) return DONE_UNIT;
        for (;;) {
          if (st.current === undefined) {
            const raw = up();
            if (isStep(raw)) return rechunkAsync(up, raw, target, st);
            if (raw instanceof Done) {
              st.ended = true;
              if (st.chunk.length === 0) return raw;
              const out = st.chunk;
              st.chunk = [];
              return out;
            }
            const arr = asChunk(raw);
            if (st.chunk.length === 0 && arr.length === target) return arr;
            if (st.chunk.length + arr.length < target) {
              for (let i = 0; i < arr.length; i++) st.chunk.push(arr[i]);
              continue;
            }
            st.current = arr;
            st.index = 0;
          }
          while (st.index < st.current.length) {
            st.chunk.push(st.current[st.index++]);
            if (st.chunk.length === target) {
              const out = st.chunk;
              st.chunk = [];
              return out;
            }
          }
          st.current = undefined;
          st.index = 0;
        }
      };
    });
  };

export const grouped =
  (n: number) =>
  (self: RtStream): RtStream =>
    chunks(rechunk(n)(self));

interface SlidingState {
  list: Array<unknown>;
  emitted: boolean;
  skip: number;
  ended: boolean;
  cause: Cause | undefined;
}

const slidingFlush = (st: SlidingState, windowSize: number, stepSize: number): Array<unknown> | undefined => {
  if (st.list.length === 0 || (st.emitted && st.list.length <= windowSize - stepSize)) {
    return undefined;
  }
  const out = st.list;
  st.list = [];
  return [out];
};

const slidingPush = (
  arr: ReadonlyArray<unknown>,
  st: SlidingState,
  windowSize: number,
  stepSize: number,
): Array<unknown> | undefined => {
  for (let i = 0; i < arr.length; i++) st.list.push(arr[i]);
  if (st.skip > 0) {
    const len = st.list.length;
    const dropN = Math.min(st.skip, len);
    st.list = st.list.slice(dropN);
    st.skip = Math.max(0, st.skip - len);
  }
  if (st.list.length < windowSize) return undefined;
  st.emitted = true;
  const windows: Array<unknown> = [];
  while (st.list.length >= windowSize) {
    windows.push(st.list.slice(0, windowSize));
    const len = st.list.length;
    st.list = st.list.slice(Math.min(stepSize, len));
    st.skip = Math.max(0, stepSize - len);
  }
  return windows;
};

function* slidingAsync(
  up: Pull,
  first: unknown,
  st: SlidingState,
  windowSize: number,
  stepSize: number,
): Run {
  let step: unknown = first;
  for (;;) {
    const exit = asExit(yield exitOf(() => step));
    if (exit.cause !== undefined) {
      st.cause = exit.cause;
      const tail = slidingFlush(st, windowSize, stepSize);
      if (tail !== undefined) return tail;
      return raise(exit.cause);
    }
    const item = exit.value;
    if (item instanceof Done) {
      st.ended = true;
      const tail = slidingFlush(st, windowSize, stepSize);
      return tail ?? item;
    }
    const windows = slidingPush(asChunk(item), st, windowSize, stepSize);
    if (windows !== undefined) return windows;
    step = up();
  }
}

export const slidingSize =
  (size: number, step: number) =>
  (self: RtStream): RtStream => {
    const windowSize = Math.max(1, size | 0);
    const stepSize = Math.max(1, step | 0);
    return streamTransformPull(streamOf(self), (up) => {
      const st: SlidingState = { list: [], emitted: false, skip: 0, ended: false, cause: undefined };
      return () => {
        if (st.cause !== undefined) return raise(st.cause);
        if (st.ended) return DONE_UNIT;
        for (;;) {
          let raw: unknown;
          try {
            raw = up();
          } catch (thrown) {
            const tail = slidingFlush(st, windowSize, stepSize);
            if (tail !== undefined) {
              st.cause = causeOf(thrown);
              return tail;
            }
            throw thrown;
          }
          if (isStep(raw)) return slidingAsync(up, raw, st, windowSize, stepSize);
          if (raw instanceof Done) {
            st.ended = true;
            const tail = slidingFlush(st, windowSize, stepSize);
            return tail ?? raw;
          }
          const windows = slidingPush(asChunk(raw), st, windowSize, stepSize);
          if (windows !== undefined) return windows;
        }
      };
    });
  };

export const sliding =
  (size: number) =>
  (self: RtStream): RtStream =>
    slidingSize(size, 1)(self);

export const split =
  (p: (a: unknown) => boolean) =>
  (self: RtStream): RtStream =>
    streamMapAccumArray(
      streamOf(self),
      (): Array<unknown> => [],
      (state, chunk) => {
        let acc = state;
        const out: Array<unknown> = [];
        for (let i = 0; i < chunk.length; i++) {
          const a = chunk[i];
          if (p(a)) {
            if (acc.length > 0) {
              out.push(acc);
              acc = [];
            }
          } else {
            acc.push(a);
          }
        }
        return [acc, out];
      },
      (acc) => (acc.length > 0 ? [acc] : undefined),
    );

export const groupAdjacentBy =
  (f: (a: unknown) => unknown) =>
  (self: RtStream): RtStream =>
    streamMapAccumArray(
      streamOf(self),
      () => ({ has: false, key: undefined as unknown, group: [] as Array<unknown> }),
      (st, chunk) => {
        const out: Array<unknown> = [];
        for (let i = 0; i < chunk.length; i++) {
          const a = chunk[i];
          const k = f(a);
          if (!st.has) {
            st.has = true;
            st.key = k;
            st.group = [a];
          } else if (equals(k, st.key)) {
            st.group.push(a);
          } else {
            out.push([st.key, st.group]);
            st.key = k;
            st.group = [a];
          }
        }
        return [st, out];
      },
      (st) => (st.has && st.group.length > 0 ? [[st.key, st.group]] : undefined),
    );

// ---------------------------------------------------------------------------
// Stateful transforms: mapAccum*, scan*, collect, accumulate, changes*, intersperse*
// ---------------------------------------------------------------------------

export const flickMapAccum =
  (initial: unknown, f: (s: unknown, a: unknown) => readonly [unknown, ReadonlyArray<unknown>]) =>
  (self: RtStream): RtStream =>
    streamMapAccumArray(
      streamOf(self),
      () => initial,
      (state, chunk) => {
        let s = state;
        const out: Array<unknown> = [];
        for (let i = 0; i < chunk.length; i++) {
          const [ns, vals] = f(s, chunk[i]);
          s = ns;
          for (let j = 0; j < vals.length; j++) out.push(vals[j]);
        }
        return [s, out];
      },
    );

export const flickMapAccumArray =
  (initial: unknown, f: (s: unknown, chunk: ReadonlyArray<unknown>) => readonly [unknown, ReadonlyArray<unknown>]) =>
  (self: RtStream): RtStream =>
    streamMapAccumArray(streamOf(self), () => initial, f);

function* mapAccumEffectLoop(
  up: Pull,
  f: (s: unknown, x: unknown) => unknown,
  st: { state: unknown },
): Run {
  for (;;) {
    const raw = up();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return item;
    const res = f(st.state, item);
    const pair = asPair(isStep(res) ? yield res : res);
    st.state = pair[0];
    const emitted = asChunk(pair[1]);
    if (emitted.length > 0) return emitted;
  }
}

export const flickMapAccumEffect =
  (initial: unknown, f: (s: unknown, a: unknown) => unknown) =>
  (self: RtStream): RtStream =>
    new RtStream(
      transformPull(channelFlattenArray(streamOf(self).ch), (up) => {
        const st = { state: initial };
        return () => mapAccumEffectLoop(up, f, st);
      }),
    );

export const flickMapAccumArrayEffect =
  (initial: unknown, f: (s: unknown, chunk: ReadonlyArray<unknown>) => unknown) =>
  (self: RtStream): RtStream =>
    streamTransformPull(streamOf(self), (up) => {
      const st = { state: initial };
      return () => mapAccumEffectLoop(up, (s, x) => f(s, asChunk(x)), st);
    });

export const flickScan =
  (initial: unknown, f: (s: unknown, a: unknown) => unknown) =>
  (self: RtStream): RtStream => {
    const states = streamMapAccumArray(
      streamOf(self),
      () => initial,
      (state, chunk) => {
        let s = state;
        const out: Array<unknown> = [];
        for (let i = 0; i < chunk.length; i++) {
          s = f(s, chunk[i]);
          out.push(s);
        }
        return [s, out];
      },
    );
    return streamConcat(chunkStream([initial]), states);
  };

export const flickScanEffect =
  (initial: unknown, f: (s: unknown, a: unknown) => unknown) =>
  (self: RtStream): RtStream =>
    new RtStream(
      channelMap(channelScan(initial, f)(channelFlattenArray(streamOf(self).ch)), (s) => [s]),
    );

function* collectOnePull(self: RtStream): Run {
  return [yield runCollect(self)];
}

export const collect = (self: RtStream): RtStream =>
  new RtStream(
    transformPull(streamEmpty.ch, () => {
      let ran = false;
      return () => {
        if (ran) return DONE_UNIT;
        ran = true;
        return collectOnePull(streamOf(self));
      };
    }),
  );

export const accumulate = (self: RtStream): RtStream =>
  streamMapAccumArray(
    streamOf(self),
    (): ReadonlyArray<unknown> => [],
    (acc, chunk) => {
      const combined = [...acc, ...chunk];
      return [combined, [combined]];
    },
  );

function* changesLoop(
  up: Pull,
  same: (a: unknown, last: unknown) => unknown,
  st: { first: boolean; last: unknown },
): Run {
  for (;;) {
    const raw = up();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return item;
    const chunk = asChunk(item);
    const out: Array<unknown> = [];
    let i = 0;
    if (st.first) {
      st.first = false;
      st.last = chunk[0];
      out.push(st.last);
      i = 1;
    }
    for (; i < chunk.length; i++) {
      const a = chunk[i];
      const r = same(a, st.last);
      if ((isStep(r) ? yield r : r) !== true) {
        st.last = a;
        out.push(a);
      }
    }
    if (out.length > 0) return out;
  }
}

const streamChangesWith = (self: RtStream, same: (a: unknown, last: unknown) => unknown): RtStream =>
  streamTransformPull(self, (up) => {
    const st = { first: true, last: undefined as unknown };
    return () => changesLoop(up, same, st);
  });

export const changes = (self: RtStream): RtStream => streamChangesWith(streamOf(self), equals);

export const changesWith =
  (f: (a: unknown, b: unknown) => boolean) =>
  (self: RtStream): RtStream =>
    streamChangesWith(streamOf(self), f);

export const changesWithEffect =
  (f: (a: unknown, b: unknown) => unknown) =>
  (self: RtStream): RtStream =>
    streamChangesWith(streamOf(self), f);

export const intersperse =
  (element: unknown) =>
  (self: RtStream): RtStream =>
    streamTransformPull(streamOf(self), (up) => {
      let first = true;
      const format = (chunk: ReadonlyArray<unknown>): Array<unknown> => {
        const out: Array<unknown> = [];
        if (!first) out.push(element);
        first = false;
        for (let i = 0; i < chunk.length; i++) {
          out.push(chunk[i]);
          if (i < chunk.length - 1) out.push(element);
        }
        return out;
      };
      return () => {
        const raw = up();
        if (isStep(raw)) return intersperseAsync(raw, format);
        if (raw instanceof Done) return raw;
        return format(asChunk(raw));
      };
    });

function* intersperseAsync(first: unknown, format: (chunk: ReadonlyArray<unknown>) => Array<unknown>): Run {
  const item = yield first;
  if (item instanceof Done) return item;
  return format(asChunk(item));
}

export const intersperseAffixes =
  (options: { readonly start: unknown; readonly middle: unknown; readonly end: unknown }) =>
  (self: RtStream): RtStream =>
    streamConcat(
      streamConcat(chunkStream([options.start]), intersperse(options.middle)(self)),
      chunkStream([options.end]),
    );
