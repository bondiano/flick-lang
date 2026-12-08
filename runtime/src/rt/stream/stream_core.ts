// Stream sources, runners, and text/byte transforms on Flick's own runtime.
import { none, some } from "../../core/data.ts";
import { type Cause, die, fail, raise } from "../cause.ts";
import { type Duration, sleep } from "../duration.ts";
import {
  type Run,
  Suspend,
  asExit,
  chunkShouldYield,
  currentOwner,
  exitOf,
  yieldNow,
} from "../fiber.ts";
import type { Failure } from "../outcome.ts";
import { type Owner, addTo } from "../owner.ts";
import {
  Queue,
  end as endQueue,
  offerAll as queueOfferAll,
} from "../effect/Queue.ts";
import { DEFAULT_METADATA, type Metadata, type Schedule } from "../effect/Schedule.ts";
import { steppedOf, stepper, withMetadata } from "../schedule.ts";
import {
  type BufferOptions,
  type Channel,
  DEFAULT_CHUNK_SIZE,
  DONE_UNIT,
  Done,
  type Pull,
  RtStream,
  asChunk,
  asNumber,
  asOption,
  asPair,
  doneOf,
  forkIn,
  fromTransform,
  fromTransformBracket,
  haltPull,
  isStep,
  queueOfBuffer,
  runWith,
  streamOf,
  toPullScoped,
} from "./pull.ts";
import {
  streamFromPull,
  streamTransformPull,
} from "./stream_basic.ts";
import {
  channelDecodeText,
  channelEncodeText,
  channelFailCause,
  channelFlatMap,
  channelFromArray,
  channelFromEffect,
  channelSplitLines,
  channelSuspend,
  fromAsyncIterableArray,
  fromQueueArray,
  fromReadableStream,
  never as channelNever,
  runHead as channelRunHead,
  runLast as channelRunLast,
} from "./channel_core.ts";

export {
  DefaultChunkSize,
  chunkStream,
  empty,
  flickRunFold,
  fromArray,
  fromQueue,
  make,
  range,
  runCollect,
  runCount,
  runDrain,
  runForEach,
  runSum,
  streamEmpty,
  streamFromPull,
  streamTransformPull,
  succeed,
} from "./stream_basic.ts";

export const streamTransformPullBracket = (
  self: RtStream,
  f: (pull: Pull, scope: Owner, forked: Owner) => Pull,
): RtStream =>
  new RtStream(
    fromTransformBracket((_upstream, scope, forked) => f(toPullScoped(self.ch, scope), scope, forked)),
  );

// ---------------------------------------------------------------------------
// Core helpers shared across stream modules
// ---------------------------------------------------------------------------

export const streamFailCause = (c: Cause): RtStream => new RtStream(channelFailCause(c));

export const streamFail = (err: unknown): RtStream => streamFailCause(fail(err));

export const streamSuspend = (f: () => RtStream): RtStream =>
  new RtStream(channelSuspend(() => f().ch));

export const onChannel = (s: RtStream, f: (ch: Channel) => Channel): RtStream =>
  new RtStream(f(streamOf(s).ch));

export const streamFlatMap = (self: RtStream, f: (a: unknown) => RtStream): RtStream =>
  new RtStream(
    channelFlatMap(
      fromTransform((upstream, scope) => {
        const pull = self.ch.transform(upstream, scope);
        let arr: ReadonlyArray<unknown> = [];
        let idx = 0;
        return () => {
          while (idx >= arr.length) {
            const raw = pull();
            if (isStep(raw)) return flattenChunkAsync(pull, raw, (next) => { arr = next; idx = 0; });
            if (raw instanceof Done) return raw;
            arr = asChunk(raw);
            idx = 0;
          }
          return arr[idx++];
        };
      }),
      (a) => f(a).ch,
    ),
  );

function* flattenChunkAsync(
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
// Async pull helpers (top-level column-0 generators)
// ---------------------------------------------------------------------------

function* singleChunkAsync(step: unknown): Run {
  return [yield step];
}

function* fromEffectDrainPull(task: () => unknown): Run {
  const res = task();
  if (isStep(res)) yield res;
  return DONE_UNIT;
}

function* fromEffectSchedulePull(
  step: (input: unknown) => Run,
  task: () => unknown,
  st: { started: boolean; last: unknown },
): Run {
  if (!st.started) {
    st.started = true;
    st.last = yield withMetadata(DEFAULT_METADATA, task);
    return [st.last];
  }
  const stepped = steppedOf(yield step(st.last));
  if (stepped.done) return doneOf(stepped.meta.output);
  st.last = yield withMetadata(stepped.meta, task);
  return [st.last];
}

function* fromListEffectPull(task: () => unknown): Run {
  const res = task();
  const list = asChunk(isStep(res) ? yield res : res);
  return list.length === 0 ? DONE_UNIT : list;
}

function* fromListEffectRepeatPull(task: () => unknown): Run {
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const res = task();
    const list = asChunk(isStep(res) ? yield res : res);
    if (list.length > 0) return list;
  }
}

function* callbackProducer(q: Queue, f: (q: Queue) => unknown): Run {
  const exit = asExit(yield exitOf(() => f(q)));
  if (exit.cause === undefined) endQueue(q);
  else q.failCause(exit.cause);
  return undefined;
}

function* tickPull(d: Duration, st: { first: boolean }): Run {
  if (st.first) {
    st.first = false;
    return [undefined];
  }
  yield sleep(d);
  return [undefined];
}

function* fromSchedulePull(step: (input: unknown) => Run): Run {
  const stepped = steppedOf(yield step(undefined));
  return stepped.done ? DONE_UNIT : [stepped.meta.output];
}

function* unfoldPull(f: (s: unknown) => unknown, st: { state: unknown }): Run {
  const res = f(st.state);
  const opt = asOption(isStep(res) ? yield res : res);
  if (opt._tag === "None") return DONE_UNIT;
  const pair = asPair(opt.value);
  st.state = pair[1];
  return [pair[0]];
}

function* paginatePull(f: (s: unknown) => unknown, st: { state: unknown; done: boolean }): Run {
  for (;;) {
    if (st.done) return DONE_UNIT;
    if (chunkShouldYield()) yield yieldNow();
    const res = f(st.state);
    const pair = asPair(isStep(res) ? yield res : res);
    const nextOpt = asOption(pair[1]);
    if (nextOpt._tag === "Some") st.state = nextOpt.value;
    else st.done = true;
    const page = asChunk(pair[0]);
    if (page.length > 0) return page;
  }
}

function* limitBytesAsync(
  limit: bigint,
  onLimit: RtStream,
  scope: Owner,
  st: { total: bigint; instead: Pull | undefined },
  first: unknown,
): Run {
  const item = yield first;
  if (item instanceof Done) return item;
  const chunk = asChunk(item);
  for (let i = 0; i < chunk.length; i++) {
    st.total += BigInt(asChunk(chunk[i]).length);
    if (st.total > limit) {
      st.instead = toPullScoped(onLimit.ch, scope);
      if (i > 0) return chunk.slice(0, i);
      const next = st.instead();
      return isStep(next) ? yield next : next;
    }
  }
  return chunk;
}

// ---------------------------------------------------------------------------
// Stream Sources
// ---------------------------------------------------------------------------

export const never: RtStream = /*#__PURE__*/ new RtStream(channelNever);

export const fromIterable = (seq: Iterable<unknown>): RtStream =>
  new RtStream(
    fromTransform((_upstream, scope) => {
      const it = seq[Symbol.iterator]();
      let closed = false;
      addTo(
        scope,
        () => {
          if (!closed && typeof it.return === "function") {
            closed = true;
            it.return();
          }
        },
        true,
      );
      return () => {
        if (closed) return DONE_UNIT;
        const chunk: Array<unknown> = [];
        while (chunk.length < DEFAULT_CHUNK_SIZE) {
          const step = it.next();
          if (step.done === true) {
            closed = true;
            break;
          }
          chunk.push(step.value);
        }
        return chunk.length > 0 ? chunk : DONE_UNIT;
      };
    }),
  );

export const fromArrays = (...arrays: ReadonlyArray<ReadonlyArray<unknown>>): RtStream => {
  const chunks: Array<ReadonlyArray<unknown>> = [];
  for (let i = 0; i < arrays.length; i++) {
    const a = arrays[i];
    if (a !== undefined && a.length > 0) chunks.push(a);
  }
  return new RtStream(channelFromArray(chunks));
};

export const suspend = (f: (unit: undefined) => RtStream): RtStream =>
  streamSuspend(() => f(undefined));

const failStream = (err: unknown): RtStream => streamFail(err);
export { failStream as fail };

export const flickFailCause = (failure: Failure): RtStream => streamFailCause(failure.cause);

export const flickDie = (message: string): RtStream => streamFailCause(die(new Error(message)));

export const fromEffect = (task: () => unknown): RtStream =>
  new RtStream(
    channelFromEffect(() => {
      const res = task();
      return isStep(res) ? singleChunkAsync(res) : [res];
    }),
  );

export const fromEffectDrain = (task: () => unknown): RtStream =>
  streamFromPull(() => {
    let ran = false;
    return () => {
      if (ran) return DONE_UNIT;
      ran = true;
      return fromEffectDrainPull(task);
    };
  });

export const fromEffectRepeat = (task: () => unknown): RtStream =>
  streamFromPull(() => () => {
    const res = task();
    return isStep(res) ? singleChunkAsync(res) : [res];
  });

export const flickFromEffectSchedule =
  (s: Schedule) =>
  (task: () => unknown): RtStream =>
    streamFromPull(() => {
      const step = stepper(s);
      const st = { started: false, last: undefined as unknown };
      return () => fromEffectSchedulePull(step, task, st);
    });

export const fromArrayEffect = (task: () => unknown): RtStream =>
  streamFromPull(() => {
    let ran = false;
    return () => {
      if (ran) return DONE_UNIT;
      ran = true;
      return fromListEffectPull(task);
    };
  });

export const fromIterableEffectRepeat = (task: () => unknown): RtStream =>
  streamFromPull(() => () => fromListEffectRepeatPull(task));

export const flickUnwrap = (task: () => unknown): RtStream =>
  streamFlatMap(fromEffect(task), (s) => streamOf(s));

export const flickCallback = (producer: (q: Queue) => unknown): RtStream =>
  new RtStream(
    fromTransform((_upstream, scope) => {
      const q = new Queue(Infinity, "suspend");
      addTo(scope, () => {
        q.shutdown();
      }, true);
      forkIn(scope, () => callbackProducer(q, producer));
      return fromQueueArray(q).transform(haltPull, scope);
    }),
  );

export const tick = (interval: Duration): RtStream =>
  streamFromPull(() => {
    const st = { first: true };
    return () => tickPull(interval, st);
  });

export const fromSchedule = (s: Schedule): RtStream =>
  streamFromPull(() => {
    const step = stepper(s);
    return () => fromSchedulePull(step);
  });

export const flickFromReadableStream = (
  onError: (err: unknown) => unknown,
  readable: ReadableStream<unknown>,
): RtStream =>
  new RtStream(
    fromReadableStream({
      evaluate: () => readable,
      onError,
      releaseLockOnEnd: true,
    }),
  );

export const flickFromAsyncIterable = (
  onError: (err: unknown) => unknown,
  iterable: AsyncIterable<unknown>,
): RtStream => new RtStream(fromAsyncIterableArray(iterable, onError));

interface EventTargetLike {
  addEventListener(type: string, listener: (event: unknown) => void): void;
  removeEventListener(type: string, listener: (event: unknown) => void): void;
}

export const flickFromEventListener = (type: string, target: EventTargetLike): RtStream =>
  new RtStream(
    fromTransform((_upstream, scope) => {
      const q = new Queue(Infinity, "suspend");
      const listener = (event: unknown): void => {
        q.offerNow(event);
      };
      target.addEventListener(type, listener);
      addTo(
        scope,
        () => {
          target.removeEventListener(type, listener);
          q.shutdown();
        },
        true,
      );
      return fromQueueArray(q).transform(haltPull, scope);
    }),
  );

export const flickUnfold = (seed: unknown, f: (s: unknown) => unknown): RtStream =>
  streamFromPull(() => {
    const st = { state: seed };
    return () => unfoldPull(f, st);
  });

export const paginate = (seed: unknown, f: (s: unknown) => unknown): RtStream =>
  streamFromPull(() => {
    const st = { state: seed, done: false };
    return () => paginatePull(f, st);
  });

export const iterate = (value: unknown, next: (a: unknown) => unknown): RtStream =>
  streamFromPull(() => {
    let state = value;
    return () => {
      const a = state;
      state = next(a);
      return [a];
    };
  });

// ---------------------------------------------------------------------------
// Text and Byte Transforms
// ---------------------------------------------------------------------------

export const flickDecodeText = (self: RtStream): RtStream =>
  new RtStream(
    fromTransform((upstream, scope) =>
      channelDecodeText("utf-8").transform(streamOf(self).ch.transform(upstream, scope), scope),
    ),
  );

export const flickEncodeText = (self: RtStream): RtStream =>
  new RtStream(
    fromTransform((upstream, scope) =>
      channelEncodeText.transform(streamOf(self).ch.transform(upstream, scope), scope),
    ),
  );

export const splitLines = (self: RtStream): RtStream =>
  new RtStream(
    fromTransform((upstream, scope) =>
      channelSplitLines().transform(streamOf(self).ch.transform(upstream, scope), scope),
    ),
  );

export const flickLimitBytes =
  (limit: bigint, onLimit: RtStream) =>
  (self: RtStream): RtStream =>
    streamTransformPull(streamOf(self), (up, scope) => {
      const st = { total: 0n, instead: undefined as Pull | undefined };
      return () => {
        if (st.instead !== undefined) return st.instead();
        const raw = up();
        if (isStep(raw)) return limitBytesAsync(limit, streamOf(onLimit), scope, st, raw);
        if (raw instanceof Done) return raw;
        const chunk = asChunk(raw);
        for (let i = 0; i < chunk.length; i++) {
          st.total += BigInt(asChunk(chunk[i]).length);
          if (st.total > limit) {
            st.instead = toPullScoped(streamOf(onLimit).ch, scope);
            if (i > 0) return chunk.slice(0, i);
            return st.instead();
          }
        }
        return chunk;
      };
    });

// ---------------------------------------------------------------------------
// Stream Runners
// ---------------------------------------------------------------------------

function* runHeadStep(self: RtStream): Run {
  const opt = asOption(yield channelRunHead(streamOf(self).ch));
  if (opt._tag !== "Some") return none;
  const chunk = asChunk(opt.value);
  return chunk.length > 0 ? some(chunk[0]) : none;
}

export const runHead = (self: RtStream): Run => runHeadStep(self);

function* runLastStep(self: RtStream): Run {
  const opt = asOption(yield channelRunLast(streamOf(self).ch));
  if (opt._tag !== "Some") return none;
  const chunk = asChunk(opt.value);
  return chunk.length > 0 ? some(chunk[chunk.length - 1]) : none;
}

export const runLast = (self: RtStream): Run => runLastStep(self);

function* runFoldEffectLoop(pull: Pull, initial: unknown, f: (z: unknown, a: unknown) => unknown): Run {
  let acc = initial;
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = pull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return acc;
    const chunk = asChunk(item);
    for (let i = 0; i < chunk.length; i++) {
      const next = f(acc, chunk[i]);
      acc = isStep(next) ? yield next : next;
    }
  }
}

export const flickRunFoldEffect =
  (initial: unknown, f: (z: unknown, a: unknown) => unknown) =>
  (self: RtStream): Run =>
    runWith(streamOf(self).ch, (pull) => runFoldEffectLoop(pull, initial, f));

function* runForEachWhileLoop(pull: Pull, f: (a: unknown) => unknown): Run {
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = pull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return undefined;
    const chunk = asChunk(item);
    for (let i = 0; i < chunk.length; i++) {
      const res = f(chunk[i]);
      const cont = isStep(res) ? yield res : res;
      if (cont !== true) return undefined;
    }
  }
}

export const runForEachWhile =
  (f: (a: unknown) => unknown) =>
  (self: RtStream): Run =>
    runWith(streamOf(self).ch, (pull) => runForEachWhileLoop(pull, f));

function* runForEachArrayLoop(pull: Pull, f: (chunk: ReadonlyArray<unknown>) => unknown): Run {
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = pull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return undefined;
    const res = f(asChunk(item));
    if (isStep(res)) yield res;
  }
}

export const runForEachArray =
  (f: (chunk: ReadonlyArray<unknown>) => unknown) =>
  (self: RtStream): Run =>
    runWith(streamOf(self).ch, (pull) => runForEachArrayLoop(pull, f));

function* mkStringLoop(pull: Pull): Run {
  const parts: Array<string> = [];
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = pull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return parts.join("");
    const chunk = asChunk(item);
    for (let i = 0; i < chunk.length; i++) parts.push(String(chunk[i]));
  }
}

export const mkString = (self: RtStream): Run => runWith(streamOf(self).ch, mkStringLoop);

function* mkBytesLoop(pull: Pull): Run {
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

export const flickMkBytes = (self: RtStream): Run => runWith(streamOf(self).ch, mkBytesLoop);

function* streamIntoQueueLoop(pull: Pull, q: Queue): Run {
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = pull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return undefined;
    yield queueOfferAll(asChunk(item))(q);
  }
}

function* streamIntoQueueStep(self: RtStream, q: Queue): Run {
  const exit = asExit(yield exitOf(() => runWith(self.ch, (pull) => streamIntoQueueLoop(pull, q))));
  if (exit.cause === undefined) endQueue(q);
  else q.failCause(exit.cause);
  return undefined;
}

export const runIntoQueue =
  (q: Queue) =>
  (self: RtStream): Run =>
    streamIntoQueueStep(streamOf(self), q);

export const flickToQueue =
  (options: BufferOptions) =>
  (self: RtStream): Queue => {
    const owner = currentOwner();
    if (owner === undefined) throw new Error("Stream.to_queue requires a scope");
    const q = queueOfBuffer(options);
    addTo(owner, () => {
      q.shutdown();
    }, true);
    forkIn(owner, () => streamIntoQueueStep(streamOf(self), q));
    return q;
  };

export { type Metadata, Suspend, raise };
