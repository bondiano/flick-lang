// Shared stream transform primitives (`ScopeFibers`, `streamConcat`,
// `streamMapAccumArray`) and stream slicing combinators (take*, drop*, when).
import { type Result } from "../../core/data.ts";
import { type Cause, causeOf, raise } from "../cause.ts";
import {
  type Fiber,
  type Run,
  asExit,
  chunkShouldYield,
  currentCtx,
  exitOf,
  fork,
  yieldNow,
} from "../fiber.ts";
import { type Owner, addTo } from "../owner.ts";
import {
  DONE_UNIT,
  Done,
  type Pull,
  RtStream,
  asChunk,
  fromTransformBracket,
  haltPull,
  isStep,
  stopFiber,
  streamOf,
} from "./pull.ts";
import { channelUnwrap } from "./channel_sources.ts";
import { streamEmpty, streamTransformPull } from "./stream_core.ts";

// ---------------------------------------------------------------------------
// Internal helpers shared across stream modules
// ---------------------------------------------------------------------------

/** Tracks fibers forked into a scope so closing it stops all still-running ones. */
export class ScopeFibers {
  readonly running = new Set<Fiber>();
  closed = false;
  constructor(scope: Owner) {
    addTo(scope, () => stopScopeFibers(this), true);
  }
  fork(task: () => unknown): Fiber {
    const child = fork(task, currentCtx());
    if (this.closed) {
      child.interrupt(-1);
      return child;
    }
    this.running.add(child);
    child.observe(() => {
      this.running.delete(child);
    });
    return child;
  }
}

function* stopScopeFibers(sf: ScopeFibers): Run {
  sf.closed = true;
  const left = [...sf.running];
  sf.running.clear();
  for (const f of left) yield stopFiber(f);
  return undefined;
}

export const streamConcat = (self: RtStream, that: RtStream): RtStream =>
  new RtStream(
    fromTransformBracket((_upstream, scope) => {
      let firstDone = false;
      const left = self.ch.transform(haltPull, scope);
      let right: Pull | undefined;
      return () => {
        if (!firstDone) {
          const raw = left();
          if (isStep(raw)) return concatLeftAsync(raw, that, scope, () => { firstDone = true; }, (p) => { right = p; });
          if (!(raw instanceof Done)) return raw;
          firstDone = true;
        }
        right ??= that.ch.transform(haltPull, scope);
        return right();
      };
    }),
  );

function* concatLeftAsync(
  first: unknown,
  that: RtStream,
  scope: Owner,
  markDone: () => void,
  setRight: (p: Pull) => void,
): Run {
  const item = yield first;
  if (!(item instanceof Done)) return item;
  markDone();
  const r = that.ch.transform(haltPull, scope);
  setRight(r);
  const res = r();
  return isStep(res) ? yield res : res;
}

/** Stateful chunk accumulator with optional `onHalt` flush on normal end or failure. */
export const streamMapAccumArray = <S>(
  self: RtStream,
  initial: () => S,
  f: (state: S, chunk: ReadonlyArray<unknown>) => readonly [S, ReadonlyArray<unknown>],
  onHalt?: (state: S) => ReadonlyArray<unknown> | undefined,
): RtStream =>
  streamTransformPull(self, (up) => {
    const st = {
      state: initial(),
      ended: false,
      cause: undefined as Cause | undefined,
      pending: undefined as ReadonlyArray<unknown> | undefined,
    };
    return () => {
      if (st.pending !== undefined) {
        const out = st.pending;
        st.pending = undefined;
        return out;
      }
      if (st.cause !== undefined) return raise(st.cause);
      if (st.ended) return DONE_UNIT;
      for (;;) {
        let raw: unknown;
        try {
          raw = up();
        } catch (thrown) {
          return accumCatchSync(thrown, st, onHalt);
        }
        if (isStep(raw)) return accumAsync(up, raw, st, f, onHalt);
        if (raw instanceof Done) {
          st.ended = true;
          const tail = onHalt?.(st.state);
          return tail !== undefined && tail.length > 0 ? tail : raw;
        }
        const [nextState, emitted] = f(st.state, asChunk(raw));
        st.state = nextState;
        if (emitted.length > 0) return emitted;
      }
    };
  });

const accumCatchSync = <S>(
  thrown: unknown,
  st: { state: S; cause: Cause | undefined },
  onHalt: ((state: S) => ReadonlyArray<unknown> | undefined) | undefined,
): unknown => {
  if (onHalt !== undefined) {
    const tail = onHalt(st.state);
    if (tail !== undefined && tail.length > 0) {
      st.cause = causeOf(thrown);
      return tail;
    }
  }
  throw thrown;
};

function* accumAsync<S>(
  up: Pull,
  first: unknown,
  st: { state: S; ended: boolean; cause: Cause | undefined },
  f: (state: S, chunk: ReadonlyArray<unknown>) => readonly [S, ReadonlyArray<unknown>],
  onHalt: ((state: S) => ReadonlyArray<unknown> | undefined) | undefined,
): Run {
  let step: unknown = first;
  for (;;) {
    const exit = asExit(yield exitOf(() => step));
    if (exit.cause !== undefined) {
      st.cause = exit.cause;
      const tail = onHalt?.(st.state);
      if (tail !== undefined && tail.length > 0) return tail;
      return raise(exit.cause);
    }
    const item = exit.value;
    if (item instanceof Done) {
      st.ended = true;
      const tail = onHalt?.(st.state);
      return tail !== undefined && tail.length > 0 ? tail : item;
    }
    const [nextState, emitted] = f(st.state, asChunk(item));
    st.state = nextState;
    if (emitted.length > 0) return emitted;
    if (chunkShouldYield()) yield yieldNow();
    step = up();
  }
}

// ---------------------------------------------------------------------------
// Takes & Drops
// ---------------------------------------------------------------------------

function* takeAsync(first: unknown, st: { left: number }): Run {
  const item = yield first;
  if (item instanceof Done) return item;
  let chunk = asChunk(item);
  if (chunk.length > st.left) chunk = chunk.slice(0, st.left);
  st.left -= chunk.length;
  return chunk;
}

export const take =
  (n: number) =>
  (self: RtStream): RtStream => {
    const count = n | 0;
    if (count <= 0) return streamEmpty;
    return streamTransformPull(streamOf(self), (up) => {
      const st = { left: count };
      return () => {
        if (st.left <= 0) return DONE_UNIT;
        const raw = up();
        if (isStep(raw)) return takeAsync(raw, st);
        if (raw instanceof Done) return raw;
        let chunk = asChunk(raw);
        if (chunk.length > st.left) chunk = chunk.slice(0, st.left);
        st.left -= chunk.length;
        return chunk;
      };
    });
  };

export const takeRight =
  (n: number) =>
  (self: RtStream): RtStream => {
    const count = n | 0;
    if (count <= 0) return streamEmpty;
    return streamMapAccumArray(
      streamOf(self),
      (): Array<unknown> => [],
      (list, chunk) => {
        for (let i = 0; i < chunk.length; i++) list.push(chunk[i]);
        if (list.length > count) return [list.slice(list.length - count), []];
        return [list, []];
      },
      (list) => list,
    );
  };

function* takeUntilAsync(
  stop: (a: unknown) => unknown,
  excludeLast: boolean,
  st: { done: boolean },
  first: unknown,
): Run {
  const item = yield first;
  if (item instanceof Done) return item;
  const chunk = asChunk(item);
  for (let i = 0; i < chunk.length; i++) {
    const r = stop(chunk[i]);
    const hit = (isStep(r) ? yield r : r) === true;
    if (hit) {
      st.done = true;
      const end = excludeLast ? i : i + 1;
      return end === 0 ? DONE_UNIT : chunk.slice(0, end);
    }
  }
  return chunk;
}

function* takeUntilMidAsync(
  chunk: ReadonlyArray<unknown>,
  idx: number,
  firstRes: unknown,
  stop: (a: unknown) => unknown,
  excludeLast: boolean,
  st: { done: boolean },
): Run {
  if ((yield firstRes) === true) {
    st.done = true;
    const end = excludeLast ? idx : idx + 1;
    return end === 0 ? DONE_UNIT : chunk.slice(0, end);
  }
  for (let i = idx + 1; i < chunk.length; i++) {
    const r = stop(chunk[i]);
    if ((isStep(r) ? yield r : r) === true) {
      st.done = true;
      const end = excludeLast ? i : i + 1;
      return end === 0 ? DONE_UNIT : chunk.slice(0, end);
    }
  }
  return chunk;
}

const streamTakeUntil = (
  self: RtStream,
  stop: (a: unknown) => unknown,
  excludeLast: boolean,
): RtStream =>
  streamTransformPull(self, (up) => {
    const st = { done: false };
    return () => {
      if (st.done) return DONE_UNIT;
      const raw = up();
      if (isStep(raw)) return takeUntilAsync(stop, excludeLast, st, raw);
      if (raw instanceof Done) return raw;
      const chunk = asChunk(raw);
      for (let i = 0; i < chunk.length; i++) {
        const r = stop(chunk[i]);
        if (isStep(r)) return takeUntilMidAsync(chunk, i, r, stop, excludeLast, st);
        if (r === true) {
          st.done = true;
          const end = excludeLast ? i : i + 1;
          return end === 0 ? DONE_UNIT : chunk.slice(0, end);
        }
      }
      return chunk;
    };
  });

export const takeUntil =
  (f: (a: unknown) => boolean) =>
  (self: RtStream): RtStream =>
    streamTakeUntil(streamOf(self), f, false);

export const takeUntilEffect =
  (f: (a: unknown) => unknown) =>
  (self: RtStream): RtStream =>
    streamTakeUntil(streamOf(self), f, false);

function* notStep(step: unknown): Run {
  return (yield step) !== true;
}

export const takeWhileEffect =
  (f: (a: unknown) => unknown) =>
  (self: RtStream): RtStream =>
    streamTakeUntil(
      streamOf(self),
      (a) => {
        const r = f(a);
        return isStep(r) ? notStep(r) : r !== true;
      },
      true,
    );

export const takeWhile =
  (f: (a: unknown) => boolean) =>
  (self: RtStream): RtStream =>
    streamTakeUntil(streamOf(self), (a) => !f(a), true);

export const takeWhileFilter =
  (f: (a: unknown) => Result<unknown, unknown>) =>
  (self: RtStream): RtStream =>
    streamTransformPull(streamOf(self), (up) => {
      let done = false;
      return () => {
        for (;;) {
          if (done) return DONE_UNIT;
          const raw = up();
          if (isStep(raw)) return takeWhileFilterAsync(up, raw, f, () => { done = true; });
          if (raw instanceof Done) return raw;
          const chunk = asChunk(raw);
          const out: Array<unknown> = [];
          for (let i = 0; i < chunk.length; i++) {
            const res = f(chunk[i]);
            if (res._tag !== "Success") {
              done = true;
              break;
            }
            out.push(res.success);
          }
          if (out.length > 0) return out;
        }
      };
    });

function* takeWhileFilterAsync(
  up: Pull,
  first: unknown,
  f: (a: unknown) => Result<unknown, unknown>,
  markDone: () => void,
): Run {
  let item = yield first;
  for (;;) {
    if (item instanceof Done) return item;
    const chunk = asChunk(item);
    const out: Array<unknown> = [];
    for (let i = 0; i < chunk.length; i++) {
      const res = f(chunk[i]);
      if (res._tag !== "Success") {
        markDone();
        return out.length > 0 ? out : DONE_UNIT;
      }
      out.push(res.success);
    }
    if (out.length > 0) return out;
    const raw = up();
    item = isStep(raw) ? yield raw : raw;
  }
}

function* dropAsync(up: Pull, first: unknown, count: number, st: { dropped: number }): Run {
  let item = yield first;
  for (;;) {
    if (item instanceof Done) return item;
    const chunk = asChunk(item);
    if (st.dropped >= count) return chunk;
    st.dropped += chunk.length;
    if (st.dropped > count) return chunk.slice(chunk.length - (st.dropped - count));
    const raw = up();
    item = isStep(raw) ? yield raw : raw;
  }
}

export const drop =
  (n: number) =>
  (self: RtStream): RtStream => {
    const count = n | 0;
    if (count <= 0) return streamOf(self);
    return streamTransformPull(streamOf(self), (up) => {
      const st = { dropped: 0 };
      return () => {
        for (;;) {
          const raw = up();
          if (isStep(raw)) return dropAsync(up, raw, count, st);
          if (raw instanceof Done) return raw;
          const chunk = asChunk(raw);
          if (st.dropped >= count) return chunk;
          st.dropped += chunk.length;
          if (st.dropped > count) return chunk.slice(chunk.length - (st.dropped - count));
        }
      };
    });
  };

function* dropWhileLoop(up: Pull, dropPred: (a: unknown) => unknown, st: { dropping: boolean }): Run {
  while (st.dropping) {
    const raw = up();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return item;
    const chunk = asChunk(item);
    for (let i = 0; i < chunk.length; i++) {
      const r = dropPred(chunk[i]);
      if ((isStep(r) ? yield r : r) !== true) {
        st.dropping = false;
        return chunk.slice(i);
      }
    }
  }
  const raw = up();
  return isStep(raw) ? yield raw : raw;
}

const streamDropWhile = (self: RtStream, dropPred: (a: unknown) => unknown): RtStream =>
  streamTransformPull(self, (up) => {
    const st = { dropping: true };
    return () => {
      if (!st.dropping) return up();
      for (;;) {
        const raw = up();
        if (isStep(raw)) return dropWhileStepAsync(up, raw, dropPred, st);
        if (raw instanceof Done) return raw;
        const chunk = asChunk(raw);
        for (let i = 0; i < chunk.length; i++) {
          const r = dropPred(chunk[i]);
          if (isStep(r)) return dropWhileMidAsync(up, chunk, i, r, dropPred, st);
          if (r !== true) {
            st.dropping = false;
            return chunk.slice(i);
          }
        }
      }
    };
  });

function* dropWhileStepAsync(
  up: Pull,
  first: unknown,
  dropPred: (a: unknown) => unknown,
  st: { dropping: boolean },
): Run {
  const item = yield first;
  if (item instanceof Done) return item;
  const chunk = asChunk(item);
  for (let i = 0; i < chunk.length; i++) {
    const r = dropPred(chunk[i]);
    if ((isStep(r) ? yield r : r) !== true) {
      st.dropping = false;
      return chunk.slice(i);
    }
  }
  return yield dropWhileLoop(up, dropPred, st);
}

function* dropWhileMidAsync(
  up: Pull,
  chunk: ReadonlyArray<unknown>,
  idx: number,
  firstRes: unknown,
  dropPred: (a: unknown) => unknown,
  st: { dropping: boolean },
): Run {
  if ((yield firstRes) !== true) {
    st.dropping = false;
    return chunk.slice(idx);
  }
  for (let i = idx + 1; i < chunk.length; i++) {
    const r = dropPred(chunk[i]);
    if ((isStep(r) ? yield r : r) !== true) {
      st.dropping = false;
      return chunk.slice(i);
    }
  }
  return yield dropWhileLoop(up, dropPred, st);
}

export const dropWhile =
  (f: (a: unknown) => boolean) =>
  (self: RtStream): RtStream =>
    streamDropWhile(streamOf(self), f);

export const dropWhileEffect =
  (f: (a: unknown) => unknown) =>
  (self: RtStream): RtStream =>
    streamDropWhile(streamOf(self), f);

export const dropWhileFilter =
  (f: (a: unknown) => Result<unknown, unknown>) =>
  (self: RtStream): RtStream =>
    streamDropWhile(streamOf(self), (a) => f(a)._tag === "Success");

export const dropUntil =
  (f: (a: unknown) => boolean) =>
  (self: RtStream): RtStream =>
    drop(1)(streamDropWhile(streamOf(self), (a) => !f(a)));

export const dropUntilEffect =
  (f: (a: unknown) => unknown) =>
  (self: RtStream): RtStream =>
    drop(1)(
      streamDropWhile(streamOf(self), (a) => {
        const r = f(a);
        return isStep(r) ? notStep(r) : r !== true;
      }),
    );

function* dropRightAsync(
  up: Pull,
  first: unknown,
  count: number,
  st: { list: Array<unknown> },
): Run {
  let item = yield first;
  for (;;) {
    if (item instanceof Done) return item;
    const chunk = asChunk(item);
    for (let i = 0; i < chunk.length; i++) st.list.push(chunk[i]);
    const takeN = st.list.length - count;
    if (takeN > 0) {
      const items = st.list.slice(0, takeN);
      st.list = st.list.slice(takeN);
      return items;
    }
    const raw = up();
    item = isStep(raw) ? yield raw : raw;
  }
}

export const dropRight =
  (n: number) =>
  (self: RtStream): RtStream => {
    const count = n | 0;
    if (count <= 0) return streamOf(self);
    return streamTransformPull(streamOf(self), (up) => {
      const st = { list: [] as Array<unknown> };
      return () => {
        for (;;) {
          const raw = up();
          if (isStep(raw)) return dropRightAsync(up, raw, count, st);
          if (raw instanceof Done) return raw;
          const chunk = asChunk(raw);
          for (let i = 0; i < chunk.length; i++) st.list.push(chunk[i]);
          const takeN = st.list.length - count;
          if (takeN > 0) {
            const items = st.list.slice(0, takeN);
            st.list = st.list.slice(takeN);
            return items;
          }
        }
      };
    });
  };

function* whenTask(test: () => unknown, self: RtStream): Run {
  const res = test();
  const okVal = (isStep(res) ? yield res : res) === true;
  return okVal ? self.ch : streamEmpty.ch;
}

export const when =
  (test: () => unknown) =>
  (self: RtStream): RtStream =>
    new RtStream(channelUnwrap(() => whenTask(test, streamOf(self))));
