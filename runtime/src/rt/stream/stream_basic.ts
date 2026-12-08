// Lightweight core Stream sources, transforms, and runners with minimal
// imports so common pipelines avoid loading schedule, tracer, or sink modules.
import { type Run, chunkShouldYield, yieldNow } from "../fiber.ts";
import type { Owner } from "../owner.ts";
import { type Queue, awaitTakeAllOrDone, flickTakeAll as queueTakeAll } from "../effect/Queue.ts";
import {
  DEFAULT_CHUNK_SIZE,
  DONE_UNIT,
  Done,
  type Pull,
  RtStream,
  type StreamPlan,
  asChunk,
  asNumber,
  asOption,
  fromPull,
  fromTransform,
  haltPull,
  isStep,
  runWith,
  streamOf,
  toPullScoped,
} from "./pull_core.ts";

// ---------------------------------------------------------------------------
// Basic channel/stream constructors
// ---------------------------------------------------------------------------

const emptyCh = /*#__PURE__*/ fromPull(() => () => DONE_UNIT);

export const streamEmpty: RtStream = /*#__PURE__*/ new RtStream(emptyCh);
export const empty: RtStream = streamEmpty;
export const DefaultChunkSize = DEFAULT_CHUNK_SIZE;

const succeedChunkChannel = (chunk: ReadonlyArray<unknown>) =>
  fromPull(() => {
    let sent = false;
    return () => {
      if (sent) return DONE_UNIT;
      sent = true;
      return chunk;
    };
  });

export const chunkStream = (chunk: ReadonlyArray<unknown>): RtStream =>
  chunk.length === 0 ? streamEmpty : new RtStream(succeedChunkChannel(chunk));

export const succeed = (a: unknown): RtStream => chunkStream([a]);
export const make = (...values: ReadonlyArray<unknown>): RtStream => chunkStream(values);
export const fromArray = (xs: ReadonlyArray<unknown>): RtStream =>
  xs.length === 0 ? streamEmpty : new RtStream(succeedChunkChannel(xs), { kind: "array", xs });

export const streamFromPull = (f: () => Pull): RtStream => new RtStream(fromPull(f));

export const streamTransformPull = (
  self: RtStream,
  f: (pull: Pull, scope: Owner) => Pull,
): RtStream =>
  new RtStream(fromTransform((_upstream, scope) => f(toPullScoped(self.ch, scope), scope)));

export const range = (lo: number, hi: number): RtStream => {
  const low = lo | 0;
  const high = hi | 0;
  if (low > high) return streamEmpty;
  return new RtStream(
    fromPull(() => {
      let start = low;
      let done = false;
      return () => {
        if (done) return DONE_UNIT;
        let n = high - start + 1;
        if (n > DEFAULT_CHUNK_SIZE) {
          n = DEFAULT_CHUNK_SIZE;
        } else {
          done = true;
        }
        const chunk: Array<number> = [];
        for (let i = 0; i < n; i++) chunk.push((start + i) | 0);
        start += n;
        return chunk;
      };
    }),
    { kind: "range", lo: low, hi: high },
  );
};

function* fromQueueArrayStep(q: Queue): Run {
  const opt = asOption(yield queueTakeAll(q));
  return opt._tag === "Some" ? opt.value : DONE_UNIT;
}

export const fromQueue = (q: Queue): RtStream =>
  new RtStream(
    fromPull(() => () => {
      const ready = q.tryTakeAllOrDone();
      if (ready !== false) return ready._tag === "Some" ? ready.value : DONE_UNIT;
      return fromQueueArrayStep(q);
    }),
    { kind: "queue", q },
  );

// ---------------------------------------------------------------------------
// Basic pure & effectful transforms
// ---------------------------------------------------------------------------

function* mapChunksAsync(
  up: Pull,
  first: unknown,
  f: (chunk: ReadonlyArray<unknown>) => ReadonlyArray<unknown>,
): Run {
  let item = yield first;
  for (;;) {
    if (item instanceof Done) return item;
    const out = f(asChunk(item));
    if (out.length > 0) return out;
    if (chunkShouldYield()) yield yieldNow();
    const raw = up();
    item = isStep(raw) ? yield raw : raw;
  }
}

/** Pure chunk mapper: stays completely synchronous when upstream is synchronous. */
export const mapChunksSync = (
  self: RtStream,
  f: (chunk: ReadonlyArray<unknown>) => ReadonlyArray<unknown>,
): RtStream =>
  streamTransformPull(self, (up) => () => {
    for (;;) {
      const raw = up();
      if (isStep(raw)) return mapChunksAsync(up, raw, f);
      if (raw instanceof Done) return raw;
      const out = f(asChunk(raw));
      if (out.length > 0) return out;
    }
  });

export const map =
  (f: (a: unknown) => unknown) =>
  (self: RtStream): RtStream => {
    const src = streamOf(self);
    const base = mapChunksSync(src, (chunk) => {
      const out: Array<unknown> = [];
      for (let i = 0; i < chunk.length; i++) out.push(f(chunk[i]));
      return out;
    });
    return new RtStream(base.ch, { kind: "map", src, f });
  };

export const filter =
  (p: (a: unknown) => boolean) =>
  (self: RtStream): RtStream => {
    const src = streamOf(self);
    const base = mapChunksSync(src, (chunk) => {
      const out: Array<unknown> = [];
      for (let i = 0; i < chunk.length; i++) {
        const x = chunk[i];
        if (p(x)) out.push(x);
      }
      return out;
    });
    return new RtStream(base.ch, { kind: "filter", src, p });
  };

function* mapEffectSingleAsync(step: unknown): Run {
  return [yield step];
}

function* mapEffectPullAsync(
  up: Pull,
  first: unknown,
  f: (a: unknown) => unknown,
  st: { chunk: ReadonlyArray<unknown>; idx: number },
): Run {
  let item = yield first;
  for (;;) {
    if (item instanceof Done) return item;
    const chunk = asChunk(item);
    if (chunk.length > 0) {
      st.chunk = chunk;
      st.idx = 1;
      const res = f(chunk[0]);
      return [isStep(res) ? yield res : res];
    }
    const raw = up();
    item = isStep(raw) ? yield raw : raw;
  }
}

/** Sequential element-wise `mapEffect`: stays zero-generator when `f` returns a plain value. */
export const streamMapEffectSeq = (self: RtStream, f: (a: unknown) => unknown): RtStream => {
  const base = streamTransformPull(self, (up) => {
    const st = { chunk: [] as ReadonlyArray<unknown>, idx: 0 };
    return () => {
      while (st.idx >= st.chunk.length) {
        const raw = up();
        if (isStep(raw)) return mapEffectPullAsync(up, raw, f, st);
        if (raw instanceof Done) return raw;
        st.chunk = asChunk(raw);
        st.idx = 0;
      }
      const res = f(st.chunk[st.idx++]);
      return isStep(res) ? mapEffectSingleAsync(res) : [res];
    };
  });
  return new RtStream(base.ch, { kind: "mapEffect", src: self, f });
};

export const mapEffect =
  (f: (a: unknown) => unknown) =>
  (self: RtStream): RtStream =>
    streamMapEffectSeq(streamOf(self), f);

// ---------------------------------------------------------------------------
// Fused linear plan runner & core stream runners
// ---------------------------------------------------------------------------

type LinearStage =
  | { readonly kind: "map"; readonly f: (a: unknown) => unknown }
  | { readonly kind: "filter"; readonly p: (a: unknown) => boolean }
  | { readonly kind: "mapEffect"; readonly f: (a: unknown) => unknown };

interface DecomposedPlan {
  readonly base:
    | { readonly kind: "range"; readonly lo: number; readonly hi: number }
    | { readonly kind: "array"; readonly xs: ReadonlyArray<unknown> }
    | { readonly kind: "queue"; readonly q: Queue }
    | { readonly kind: "stream"; readonly src: RtStream };
  readonly stages: ReadonlyArray<LinearStage>;
  readonly hasEffect: boolean;
}

const decomposePlan = (stream: RtStream): DecomposedPlan | undefined => {
  if (stream.plan === undefined) return undefined;
  const rev: Array<LinearStage> = [];
  let hasEffect = false;
  let cur: RtStream = stream;
  while (cur.plan !== undefined) {
    const p: StreamPlan = cur.plan;
    if (p.kind === "range") {
      rev.reverse();
      return { base: { kind: "range", lo: p.lo, hi: p.hi }, stages: rev, hasEffect };
    }
    if (p.kind === "array") {
      rev.reverse();
      return { base: { kind: "array", xs: p.xs }, stages: rev, hasEffect };
    }
    if (p.kind === "queue") {
      rev.reverse();
      return { base: { kind: "queue", q: p.q }, stages: rev, hasEffect };
    }
    if (p.kind === "map") {
      rev.push({ kind: "map", f: p.f });
      cur = p.src;
    } else if (p.kind === "filter") {
      rev.push({ kind: "filter", p: p.p });
      cur = p.src;
    } else {
      hasEffect = true;
      rev.push({ kind: "mapEffect", f: p.f });
      cur = p.src;
    }
  }
  if (rev.length === 0) return undefined;
  rev.reverse();
  return { base: { kind: "stream", src: cur }, stages: rev, hasEffect };
};

function* runFoldPureRangeResume(
  startX: number,
  hi: number,
  stages: ReadonlyArray<LinearStage>,
  initial: unknown,
  fold: (z: unknown, a: unknown) => unknown,
): Run {
  yield yieldNow();
  return runFoldPureRangeSync(startX, hi, stages, initial, fold);
}

const runFoldPureRangeSync = (
  lo: number,
  hi: number,
  stages: ReadonlyArray<LinearStage>,
  initial: unknown,
  fold: (z: unknown, a: unknown) => unknown,
): unknown => {
  let acc = initial;
  const sLen = stages.length;
  if (sLen === 0) {
    let x = lo;
    while (x <= hi) {
      if (chunkShouldYield()) return runFoldPureRangeResume(x, hi, stages, acc, fold);
      const end = Math.min(hi, x + DEFAULT_CHUNK_SIZE - 1);
      for (; x <= end; x++) acc = fold(acc, x | 0);
    }
    return acc;
  }
  const s0 = stages[0];
  const s1 = stages[1];
  if (sLen === 1 && s0 !== undefined && s0.kind === "map") {
    const f0 = s0.f;
    let x = lo;
    while (x <= hi) {
      if (chunkShouldYield()) return runFoldPureRangeResume(x, hi, stages, acc, fold);
      const end = Math.min(hi, x + DEFAULT_CHUNK_SIZE - 1);
      for (; x <= end; x++) acc = fold(acc, f0(x | 0));
    }
    return acc;
  }
  if (sLen === 2 && s0 !== undefined && s1 !== undefined && s0.kind === "map" && s1.kind === "filter") {
    const f0 = s0.f;
    const p1 = s1.p;
    let x = lo;
    while (x <= hi) {
      if (chunkShouldYield()) return runFoldPureRangeResume(x, hi, stages, acc, fold);
      const end = Math.min(hi, x + DEFAULT_CHUNK_SIZE - 1);
      for (; x <= end; x++) {
        const v = f0(x | 0);
        if (p1(v)) acc = fold(acc, v);
      }
    }
    return acc;
  }
  let x = lo;
  while (x <= hi) {
    if (chunkShouldYield()) return runFoldPureRangeResume(x, hi, stages, acc, fold);
    const end = Math.min(hi, x + DEFAULT_CHUNK_SIZE - 1);
    outer: for (; x <= end; x++) {
      let v: unknown = x | 0;
      for (let j = 0; j < sLen; j++) {
        const st = stages[j];
        if (st === undefined) continue;
        if (st.kind === "map") v = st.f(v);
        else if (st.kind === "filter" && !st.p(v)) continue outer;
      }
      acc = fold(acc, v);
    }
  }
  return acc;
};

function* runFoldEffectRangeResume(
  startX: number,
  hi: number,
  stages: ReadonlyArray<LinearStage>,
  initial: unknown,
  fold: (z: unknown, a: unknown) => unknown,
  firstStep: unknown,
  hasFirst: boolean,
): Run {
  let acc = initial;
  let x = startX;
  const sLen = stages.length;
  const s0 = stages[0];
  if (sLen === 1 && s0 !== undefined && s0.kind === "mapEffect") {
    const f0 = s0.f;
    if (hasFirst) {
      acc = fold(acc, yield firstStep);
      x++;
    } else {
      yield yieldNow();
    }
    while (x <= hi) {
      if (chunkShouldYield()) yield yieldNow();
      const end = Math.min(hi, x + DEFAULT_CHUNK_SIZE - 1);
      for (; x <= end; x++) {
        const res = f0(x | 0);
        acc = fold(acc, typeof res === "object" && res !== null && isStep(res) ? yield res : res);
      }
    }
    return acc;
  }
  if (!hasFirst) yield yieldNow();
  while (x <= hi) {
    if (chunkShouldYield()) yield yieldNow();
    const end = Math.min(hi, x + DEFAULT_CHUNK_SIZE - 1);
    outer: for (; x <= end; x++) {
      let v: unknown = x | 0;
      for (let j = 0; j < sLen; j++) {
        const st = stages[j];
        if (st === undefined) continue;
        if (st.kind === "map") v = st.f(v);
        else if (st.kind === "filter") {
          if (!st.p(v)) continue outer;
        } else {
          const res = st.f(v);
          v = typeof res === "object" && res !== null && isStep(res) ? yield res : res;
        }
      }
      acc = fold(acc, v);
    }
  }
  return acc;
}

const runFoldEffectRangeSync = (
  lo: number,
  hi: number,
  stages: ReadonlyArray<LinearStage>,
  initial: unknown,
  fold: (z: unknown, a: unknown) => unknown,
): unknown => {
  const sLen = stages.length;
  const s0 = stages[0];
  if (sLen === 1 && s0 !== undefined && s0.kind === "mapEffect") {
    const f0 = s0.f;
    let acc = initial;
    let x = lo;
    while (x <= hi) {
      if (chunkShouldYield()) return runFoldEffectRangeResume(x, hi, stages, acc, fold, undefined, false);
      const end = Math.min(hi, x + DEFAULT_CHUNK_SIZE - 1);
      for (; x <= end; x++) {
        const res = f0(x | 0);
        if (typeof res === "object" && res !== null && isStep(res)) {
          return runFoldEffectRangeResume(x, hi, stages, acc, fold, res, true);
        }
        acc = fold(acc, res);
      }
    }
    return acc;
  }
  return runFoldEffectRangeResume(lo, hi, stages, initial, fold, undefined, false);
};

function* runFoldPlanChunksLoop(
  pull: Pull,
  stages: ReadonlyArray<LinearStage>,
  initial: unknown,
  fold: (z: unknown, a: unknown) => unknown,
): Run {
  let acc = initial;
  const sLen = stages.length;
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = pull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return acc;
    const chunk = asChunk(item);
    outer: for (let i = 0; i < chunk.length; i++) {
      let v: unknown = chunk[i];
      for (let j = 0; j < sLen; j++) {
        const st = stages[j];
        if (st === undefined) continue;
        if (st.kind === "map") v = st.f(v);
        else if (st.kind === "filter") {
          if (!st.p(v)) continue outer;
        } else {
          const res = st.f(v);
          v = isStep(res) ? yield res : res;
        }
      }
      acc = fold(acc, v);
    }
  }
}

function* runFoldPlanArrayLoop(
  xs: ReadonlyArray<unknown>,
  stages: ReadonlyArray<LinearStage>,
  initial: unknown,
  fold: (z: unknown, a: unknown) => unknown,
): Run {
  let acc = initial;
  const sLen = stages.length;
  const n = xs.length;
  let i = 0;
  while (i < n) {
    if (chunkShouldYield()) yield yieldNow();
    const end = Math.min(n, i + DEFAULT_CHUNK_SIZE);
    outer: for (; i < end; i++) {
      let v: unknown = xs[i];
      for (let j = 0; j < sLen; j++) {
        const st = stages[j];
        if (st === undefined) continue;
        if (st.kind === "map") v = st.f(v);
        else if (st.kind === "filter") {
          if (!st.p(v)) continue outer;
        } else {
          const res = st.f(v);
          v = isStep(res) ? yield res : res;
        }
      }
      acc = fold(acc, v);
    }
  }
  return acc;
}

function* runFoldLoop(pull: Pull, initial: unknown, f: (z: unknown, a: unknown) => unknown): Run {
  let acc = initial;
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = pull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return acc;
    const chunk = asChunk(item);
    for (let i = 0; i < chunk.length; i++) acc = f(acc, chunk[i]);
  }
}

function* runFoldQueueDirectLoop(q: Queue, initial: unknown, f: (z: unknown, a: unknown) => unknown): Run {
  let acc = initial;
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const ready = q.tryTakeAllOrDone();
    let chunk: ReadonlyArray<unknown>;
    if (ready !== false) {
      if (ready._tag !== "Some") return acc;
      chunk = asChunk(ready.value);
    } else {
      const next = yield awaitTakeAllOrDone(q);
      if (next === undefined) return acc;
      chunk = asChunk(next);
    }
    for (let i = 0; i < chunk.length; i++) acc = f(acc, chunk[i]);
  }
}

export const flickRunFold =
  (initial: unknown, f: (z: unknown, a: unknown) => unknown) =>
  (self: RtStream): unknown => {
    const stream = streamOf(self);
    const plan = decomposePlan(stream);
    if (plan !== undefined) {
      if (plan.base.kind === "range") {
        return plan.hasEffect
          ? runFoldEffectRangeSync(plan.base.lo, plan.base.hi, plan.stages, initial, f)
          : runFoldPureRangeSync(plan.base.lo, plan.base.hi, plan.stages, initial, f);
      }
      if (plan.base.kind === "array") {
        return runFoldPlanArrayLoop(plan.base.xs, plan.stages, initial, f);
      }
      if (plan.base.kind === "queue" && plan.stages.length === 0) {
        return runFoldQueueDirectLoop(plan.base.q, initial, f);
      }
      const baseSrc = plan.base.kind === "queue" ? fromQueue(plan.base.q) : plan.base.src;
      return runWith(baseSrc.ch, (pull) => runFoldPlanChunksLoop(pull, plan.stages, initial, f));
    }
    return runWith(stream.ch, (pull) => runFoldLoop(pull, initial, f));
  };

function* runCollectLoop(pull: Pull): Run {
  const out: Array<unknown> = [];
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = pull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return out;
    const chunk = asChunk(item);
    for (let i = 0; i < chunk.length; i++) out.push(chunk[i]);
  }
}

export const runCollect = (self: RtStream): Run => runWith(streamOf(self).ch, runCollectLoop);

function* runCountLoop(pull: Pull): Run {
  let n = 0;
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = pull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return n | 0;
    n = (n + asChunk(item).length) | 0;
  }
}

export const runCount = (self: RtStream): Run => runWith(streamOf(self).ch, runCountLoop);

function* runSumLoop(pull: Pull): Run {
  let total = 0;
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = pull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return total;
    const chunk = asChunk(item);
    for (let i = 0; i < chunk.length; i++) total += asNumber(chunk[i]);
  }
}

export const runSum = (self: RtStream): Run => runWith(streamOf(self).ch, runSumLoop);

function* runDrainLoop(pull: Pull): Run {
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = pull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return undefined;
  }
}

export const runDrain = (self: RtStream): Run => runWith(streamOf(self).ch, runDrainLoop);

function* runForEachLoop(pull: Pull, f: (a: unknown) => unknown): Run {
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = pull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return undefined;
    const chunk = asChunk(item);
    for (let i = 0; i < chunk.length; i++) {
      const res = f(chunk[i]);
      if (isStep(res)) yield res;
    }
  }
}

export const runForEach =
  (f: (a: unknown) => unknown) =>
  (self: RtStream): Run =>
    runWith(streamOf(self).ch, (pull) => runForEachLoop(pull, f));

export { haltPull };
