// Channel constructors, resource brackets, Web Streams, and AsyncIterable adapters.
import { type Option } from "../../core/data.ts";
import { type Chunk, chunkArray } from "../chunk.ts";
import { type Cause, type Exit, fail, raise } from "../cause.ts";
import { type Run, Suspend, asExit, currentFiber, exitOf } from "../fiber.ts";
import type { Failure } from "../outcome.ts";
import { type Owner, addTo, inside } from "../owner.ts";
import {
  type Queue,
  end as endQueue,
  flickTake as queueTake,
  flickTakeAll as queueTakeAll,
} from "../effect/Queue.ts";
import { type Schedule } from "../effect/Schedule.ts";
import { steppedOf, stepper } from "../schedule.ts";
import {
  type Channel,
  DEFAULT_CHUNK_SIZE,
  DONE_UNIT,
  Done,
  type Pull,
  asChunk,
  asOption,
  channelOf,
  doneOf,
  failPull,
  forkIn,
  fromPull,
  fromTransform,
  fromTransformBracket,
  haltPull,
  isStep,
  queueOfBuffer,
} from "./pull.ts";

// ---------------------------------------------------------------------------
// Internal async helpers (all top-level column-0 generators)
// ---------------------------------------------------------------------------

function* fromEffectDoneStep(task: () => unknown): Run {
  const res = task();
  return doneOf(isStep(res) ? yield res : res);
}

function* fromEffectDrainStep(task: () => unknown): Run {
  const res = task();
  if (isStep(res)) yield res;
  return DONE_UNIT;
}

function* fromQueueStep(q: Queue): Run {
  const opt = asOption(yield queueTake(q));
  return opt._tag === "Some" ? opt.value : DONE_UNIT;
}

function* fromQueueArrayStep(q: Queue): Run {
  const opt = asOption(yield queueTakeAll(q));
  return opt._tag === "Some" ? opt.value : DONE_UNIT;
}

function* fromScheduleStep(step: (input: unknown) => Run): Run {
  const stepped = steppedOf(yield step(undefined));
  return stepped.done ? doneOf(stepped.meta.output) : stepped.meta.output;
}

function* unwrapInitStep(
  task: () => unknown,
  upstream: Pull,
  scope: Owner,
  holder: { pull: Pull | undefined },
): Run {
  const ch = channelOf(yield inside(scope, task));
  const p = ch.transform(upstream, scope);
  holder.pull = p;
  const res = p();
  return isStep(res) ? yield res : res;
}

function* acquireReleaseStep(
  acquire: () => unknown,
  release: (resource: unknown) => unknown,
  scope: Owner,
): Run {
  const fiber = currentFiber();
  fiber.mask++;
  try {
    const resource = yield inside(scope, acquire);
    yield addTo(scope, () => release(resource));
    return resource;
  } finally {
    fiber.mask--;
  }
}

function* acquireUseReleaseInit(
  acquire: () => unknown,
  use: (resource: unknown) => Channel,
  release: (resource: unknown, exit: Exit) => unknown,
  upstream: Pull,
  scope: Owner,
  forked: Owner,
  holder: { pull: Pull | undefined },
): Run {
  const fiber = currentFiber();
  fiber.mask++;
  let resource: unknown;
  try {
    resource = yield inside(forked, acquire);
    yield addTo(forked, (exit: Exit) => release(resource, exit));
  } finally {
    fiber.mask--;
  }
  const ch = use(resource);
  const p = ch.transform(upstream, scope);
  holder.pull = p;
  const res = p();
  return isStep(res) ? yield res : res;
}

function* producerToQueue(q: Queue, task: () => unknown): Run {
  const exit = asExit(yield exitOf(task));
  if (exit.cause === undefined) endQueue(q);
  else q.failCause(exit.cause);
  return undefined;
}

// ---------------------------------------------------------------------------
// Core constructors
// ---------------------------------------------------------------------------

export const DefaultChunkSize = DEFAULT_CHUNK_SIZE;

export const channelFromArray = (xs: ReadonlyArray<unknown>): Channel =>
  fromPull(() => {
    let i = 0;
    return () => (i >= xs.length ? DONE_UNIT : xs[i++]);
  });

export const channelFromIterableArray = (xs: ReadonlyArray<unknown>, size: number): Channel => {
  const step = Math.max(1, size | 0);
  return fromPull(() => {
    let i = 0;
    return () => {
      if (i >= xs.length) return DONE_UNIT;
      const end = Math.min(i + step, xs.length);
      const chunk = xs.slice(i, end);
      i = end;
      return chunk;
    };
  });
};

export const channelFromEffect = (task: () => unknown): Channel =>
  fromPull(() => {
    let ran = false;
    return () => {
      if (ran) return DONE_UNIT;
      ran = true;
      return task();
    };
  });

export const channelSucceed = (x: unknown): Channel =>
  fromPull(() => {
    let ran = false;
    return () => {
      if (ran) return DONE_UNIT;
      ran = true;
      return x;
    };
  });

export const channelEnd = (d: unknown): Channel => {
  const done = doneOf(d);
  return fromPull(() => () => done);
};

export const channelEmpty: Channel = /*#__PURE__*/ channelEnd(undefined);

export const channelFailCause = (c: Cause): Channel => fromPull(() => failPull(c));

export const channelSuspend = (evaluate: () => Channel): Channel =>
  fromTransform((upstream, scope) => evaluate().transform(upstream, scope));

export const channelUnwrap = (task: () => unknown): Channel =>
  fromTransform((upstream, scope) => {
    const holder: { pull: Pull | undefined } = { pull: undefined };
    return () => {
      if (holder.pull === undefined) return unwrapInitStep(task, upstream, scope, holder);
      return holder.pull();
    };
  });

export const channelIdentity: Channel = /*#__PURE__*/ fromTransform((upstream) => upstream);

export const fromArray = (xs: ReadonlyArray<unknown>): Channel => channelFromArray(xs);
export const flickFromListChunked =
  (size: number) =>
  (xs: ReadonlyArray<unknown>): Channel =>
    channelFromIterableArray(xs, size);

export const fromChunk = (chunk: Chunk<unknown>): Channel => channelFromArray(chunkArray(chunk));
export const succeed = (x: unknown): Channel => channelSucceed(x);
export const sync = (f: (unit: undefined) => unknown): Channel => channelFromEffect(() => f(undefined));
export const end = (d: unknown): Channel => channelEnd(d);
export const endSync = (f: (unit: undefined) => unknown): Channel =>
  fromPull(() => () => doneOf(f(undefined)));
export const empty: Channel = channelEmpty;
export const never: Channel = /*#__PURE__*/ fromPull(() => () => new Suspend(() => undefined));
const failChannel = (error: unknown): Channel => channelFailCause(fail(error));
export { failChannel as fail };
export const failSync = (f: (unit: undefined) => unknown): Channel =>
  fromPull(() => () => raise(fail(f(undefined))));
export const flickFailCause = (failure: Failure): Channel => channelFailCause(failure.cause);
export const flickFailCauseSync = (f: (unit: undefined) => Failure): Channel =>
  fromPull(() => () => raise(f(undefined).cause));
export const fromEffect = (task: () => unknown): Channel => channelFromEffect(task);
export const fromEffectDone = (task: () => unknown): Channel =>
  fromPull(() => () => fromEffectDoneStep(task));
export const fromEffectDrain = (task: () => unknown): Channel =>
  fromPull(() => () => fromEffectDrainStep(task));

export const fromQueue = (q: Queue): Channel =>
  fromPull(() => () => {
    const ready = q.tryTakeOrDone();
    if (ready !== false) return ready._tag === "Some" ? ready.value : DONE_UNIT;
    return fromQueueStep(q);
  });

export const fromQueueArray = (q: Queue): Channel =>
  fromPull(() => () => {
    const ready = q.tryTakeAllOrDone();
    if (ready !== false) return ready._tag === "Some" ? ready.value : DONE_UNIT;
    return fromQueueArrayStep(q);
  });

export const fromSchedule = (s: Schedule): Channel =>
  fromPull(() => {
    const step = stepper(s);
    return () => fromScheduleStep(step);
  });

export const suspend = (f: (unit: undefined) => Channel): Channel => channelSuspend(() => f(undefined));
export const unwrap = (task: () => unknown): Channel => channelUnwrap(task);
export const identity = (): Channel => channelIdentity;

interface CallbackOptions {
  readonly bufferSize: Option<number>;
  readonly strategy: Option<{ readonly _tag: string }>;
}

const makeCallbackChannel = (
  options: CallbackOptions,
  f: (q: Queue) => unknown,
  arrays: boolean,
): Channel =>
  fromTransformBracket((_upstream, _scope, forked) => {
    const q = queueOfBuffer({ capacity: options.bufferSize, strategy: options.strategy });
    addTo(forked, () => {
      q.shutdown();
    }, true);
    forkIn(forked, () => producerToQueue(q, () => f(q)));
    return (arrays ? fromQueueArray(q) : fromQueue(q)).transform(haltPull, forked);
  });

export const flickCallback = (options: CallbackOptions, f: (q: Queue) => unknown): Channel =>
  makeCallbackChannel(options, f, false);

export const flickCallbackArray = (options: CallbackOptions, f: (q: Queue) => unknown): Channel =>
  makeCallbackChannel(options, f, true);

export const flickAcquireRelease =
  (release: (a: unknown) => unknown) =>
  (acquire: () => unknown): Channel =>
    fromTransform((_upstream, scope) => {
      let ran = false;
      return () => {
        if (ran) return DONE_UNIT;
        ran = true;
        return acquireReleaseStep(acquire, release, scope);
      };
    });

export const channelAcquireUseRelease = (
  acquire: () => unknown,
  use: (a: unknown) => Channel,
  release: (a: unknown, exit: Exit) => unknown,
): Channel =>
  fromTransformBracket((upstream, scope, forked) => {
    const holder: { pull: Pull | undefined } = { pull: undefined };
    return () => {
      if (holder.pull === undefined) {
        return acquireUseReleaseInit(acquire, use, release, upstream, scope, forked, holder);
      }
      return holder.pull();
    };
  });

export const flickAcquireUseRelease = (
  acquire: () => unknown,
  use: (a: unknown) => Channel,
  release: (a: unknown, exit: Exit) => unknown,
): Channel => channelAcquireUseRelease(acquire, use, release);

// ---------------------------------------------------------------------------
// Web Streams & AsyncIterable channels
// ---------------------------------------------------------------------------

function* awaitPromiseMapped(promise: Promise<unknown>, onError: (err: unknown) => unknown): Run {
  return yield new Suspend((resolve, reject) => {
    promise.then(resolve, (err) => {
      try {
        reject(fail(onError(err)));
      } catch (defect) {
        reject(defect);
      }
    });
  });
}

function* readWebStreamStep(
  reader: ReadableStreamDefaultReader<unknown>,
  onError: (err: unknown) => unknown,
  state: { done: boolean },
  releaseLockOnEnd: boolean,
): Run {
  if (state.done) return DONE_UNIT;
  const exit = asExit(
    yield exitOf(
      () =>
        new Suspend((resolve, reject) => {
          reader.read().then(resolve, reject);
        }),
    ),
  );
  if (exit.cause !== undefined) {
    state.done = true;
    const reason = exit.cause.reasons[0];
    if (reason?._tag === "Die") return raise(fail(onError(reason.defect)));
    return raise(exit.cause);
  }
  const done = Reflect.get(Object(exit.value), "done") === true;
  if (done) {
    state.done = true;
    if (releaseLockOnEnd) {
      try {
        reader.releaseLock();
      } catch {
        // already released
      }
    }
    return DONE_UNIT;
  }
  const val: unknown = Reflect.get(Object(exit.value), "value");
  return [val];
}

function* cleanupWebReader(
  reader: ReadableStreamDefaultReader<unknown>,
  state: { done: boolean },
  releaseLockOnEnd: boolean,
): Run {
  if (!state.done) {
    state.done = true;
    yield new Suspend((resolve) => {
      reader.cancel().then(
        () => resolve(undefined),
        () => resolve(undefined),
      );
    });
  }
  if (releaseLockOnEnd) {
    try {
      reader.releaseLock();
    } catch {
      // already released
    }
  }
  return undefined;
}

export interface ReadableStreamOptions {
  readonly evaluate: (unit: undefined) => ReadableStream<unknown>;
  readonly onError: (err: unknown) => unknown;
  readonly releaseLockOnEnd: boolean;
}

export const fromReadableStream = (options: ReadableStreamOptions): Channel =>
  fromTransformBracket((_upstream, _scope, forked) => {
    const rs = options.evaluate(undefined);
    const reader = rs.getReader();
    const state = { done: false };
    addTo(forked, () => cleanupWebReader(reader, state, options.releaseLockOnEnd), true);
    return () => readWebStreamStep(reader, options.onError, state, options.releaseLockOnEnd);
  });

function* writeWebStreamLoop(
  upstream: Pull,
  writer: WritableStreamDefaultWriter<unknown>,
  onError: (err: unknown) => unknown,
  closeOnDone: boolean,
): Run {
  const exit = asExit(
    yield exitOf(() => writeWebChunks(upstream, writer, onError)),
  );
  if (exit.cause !== undefined) {
    yield new Suspend((resolve) => {
      writer.abort(exit.cause).then(
        () => resolve(undefined),
        () => resolve(undefined),
      );
    });
    try {
      writer.releaseLock();
    } catch {
      // already released
    }
    return raise(exit.cause);
  }
  if (closeOnDone) {
    yield awaitPromiseMapped(writer.close(), onError);
  }
  try {
    writer.releaseLock();
  } catch {
    // already released
  }
  return DONE_UNIT;
}

function* writeWebChunks(
  upstream: Pull,
  writer: WritableStreamDefaultWriter<unknown>,
  onError: (err: unknown) => unknown,
): Run {
  for (;;) {
    const raw = upstream();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return item;
    const chunk = asChunk(item);
    for (let i = 0; i < chunk.length; i++) {
      yield awaitPromiseMapped(writer.ready, onError);
      yield awaitPromiseMapped(writer.write(chunk[i]), onError);
    }
  }
}

export interface WritableStreamOptions {
  readonly evaluate: (unit: undefined) => WritableStream<unknown>;
  readonly onError: (err: unknown) => unknown;
  readonly closeOnDone: boolean;
}

export const fromWritableStream = (options: WritableStreamOptions): Channel =>
  fromTransform((upstream) => {
    let done = false;
    return () => {
      if (done) return DONE_UNIT;
      done = true;
      const ws = options.evaluate(undefined);
      const writer = ws.getWriter();
      return writeWebStreamLoop(upstream, writer, options.onError, options.closeOnDone);
    };
  });

export interface TransformStreamOptions {
  readonly evaluate: (unit: undefined) => TransformStream<unknown, unknown>;
  readonly onError: (err: unknown) => unknown;
  readonly closeOnDone: boolean;
  readonly releaseLockOnEnd: boolean;
}

export const fromTransformStream = (options: TransformStreamOptions): Channel =>
  fromTransformBracket((upstream, _scope, forked) => {
    const ts = options.evaluate(undefined);
    const writer = ts.writable.getWriter();
    const reader = ts.readable.getReader();
    const state = { done: false };
    addTo(forked, () => cleanupWebReader(reader, state, options.releaseLockOnEnd), true);
    forkIn(forked, () => writeWebStreamLoop(upstream, writer, options.onError, options.closeOnDone));
    return () => readWebStreamStep(reader, options.onError, state, options.releaseLockOnEnd);
  });

function* readAsyncIteratorStep(
  it: AsyncIterator<unknown, unknown>,
  onError: (err: unknown) => unknown,
  state: { done: boolean; endValue: unknown },
  wrapArray: boolean,
): Run {
  if (state.done) return doneOf(state.endValue);
  const exit = asExit(
    yield exitOf(
      () =>
        new Suspend((resolve, reject) => {
          it.next().then(resolve, reject);
        }),
    ),
  );
  if (exit.cause !== undefined) {
    state.done = true;
    const reason = exit.cause.reasons[0];
    if (reason?._tag === "Die") return raise(fail(onError(reason.defect)));
    return raise(exit.cause);
  }
  const done = Reflect.get(Object(exit.value), "done") === true;
  const val: unknown = Reflect.get(Object(exit.value), "value");
  if (done) {
    state.done = true;
    state.endValue = val;
    return doneOf(val);
  }
  return wrapArray ? [val] : val;
}

function* cleanupAsyncIterator(
  it: AsyncIterator<unknown, unknown>,
  state: { done: boolean },
): Run {
  if (!state.done && typeof it.return === "function") {
    state.done = true;
    yield new Suspend((resolve) => {
      Promise.resolve(it.return?.()).then(
        () => resolve(undefined),
        () => resolve(undefined),
      );
    });
  }
  return undefined;
}

const makeAsyncIterableChannel = (
  iterable: AsyncIterable<unknown>,
  onError: (err: unknown) => unknown,
  wrapArray: boolean,
): Channel =>
  fromTransformBracket((_upstream, _scope, forked) => {
    const it = iterable[Symbol.asyncIterator]();
    const state = { done: false, endValue: undefined as unknown };
    addTo(forked, () => cleanupAsyncIterator(it, state), true);
    return () => readAsyncIteratorStep(it, onError, state, wrapArray);
  });

export const fromAsyncIterable = (
  iterable: AsyncIterable<unknown>,
  onError: (err: unknown) => unknown,
): Channel => makeAsyncIterableChannel(iterable, onError, false);

export const fromAsyncIterableArray = (
  iterable: AsyncIterable<unknown>,
  onError: (err: unknown) => unknown,
): Channel => makeAsyncIterableChannel(iterable, onError, true);
