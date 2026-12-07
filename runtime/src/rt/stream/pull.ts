// Pull-based chunked streams, channels and sinks on Flick's own runtime,
// matching Go's `runtime-go/flickrt` design: a ready chunk passes as a plain
// JS array, normal completion returns a `Done` value without throwing, and
// failures throw `Raise` as elsewhere in the kernel.
import { type Option, type Result, type Data, none, some } from "../../core/data.ts";
import { constructorName } from "../../tags.ts";
import {
  type Cause,
  type Exit,
  combine,
  causeOf,
  cleanExit,
  empty,
  failed,
  hasRealDie,
  isFail,
  raise,
  stripSignals,
  succeeded,
} from "../cause.ts";
import {
  type Fiber,
  type Run,
  Suspend,
  Under,
  asExit,
  atMask,
  awaitFiber,
  chunkShouldYield,
  currentCtx,
  currentFiber,
  currentOwner,
  exitOf,
  fork,
  isRun,
  raiseOf,
  schedule,
  uninterruptible,
  yieldNow,
} from "../fiber.ts";
import { Owner, addTo, close, closeOwn, finalize, inside } from "../owner.ts";
import { Queue, end as endQueue, offer as offerQueue } from "../effect/Queue.ts";
import {
  type Channel,
  Done,
  type Pull,
  type RtStream,
  asChunk,
  fromTransform,
  isStep,
  runWith,
  toPullScoped,
} from "./pull_core.ts";

export {
  Channel,
  DEFAULT_CHUNK_SIZE,
  DONE_UNIT,
  Done,
  type Pull,
  RtStream,
  type StreamPlan,
  asChunk,
  asNumber,
  asOption,
  channelOf,
  doneOf,
  failPull,
  fromPull,
  fromTransform,
  haltPull,
  isDone,
  isRtStream,
  isStep,
  runWith,
  streamOf,
  toPullScoped,
  transformPull,
} from "./pull_core.ts";

/** The value a sink ends with and its optional non-empty leftover chunk. */
export interface SinkEnd {
  readonly value: unknown;
  readonly leftover: ReadonlyArray<unknown> | undefined;
}

export const sinkEnd = (value: unknown, leftover?: ReadonlyArray<unknown>): SinkEnd => ({
  value,
  leftover: leftover !== undefined && leftover.length > 0 ? leftover : undefined,
});

export class RtSink {
  declare readonly transform: (upstream: Pull, scope: Owner) => unknown;
  constructor(transform: (upstream: Pull, scope: Owner) => unknown) {
    this.transform = transform;
  }
}

export const sinkOf = (value: unknown): RtSink => {
  if (value instanceof RtSink) return value;
  throw new TypeError("not a sink of this runtime");
};

export const asSinkEnd = (value: unknown): SinkEnd => {
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- sink transforms always resolve to SinkEnd
  return value as SinkEnd;
};

export const asBigInt = (value: unknown): bigint => {
  if (typeof value === "bigint") return value;
  throw new TypeError("expected bigint");
};

export const asQueue = (value: unknown): Queue => {
  if (value instanceof Queue) return value;
  throw new TypeError("expected Queue");
};

export const asResult = (value: unknown): Result<unknown, unknown> => {
  if (typeof value === "object" && value !== null) {
    const t: unknown = Reflect.get(value, "_tag");
    if (t === "Success") return { _tag: "Success", success: Reflect.get(value, "success") };
    if (t === "Failure") return { _tag: "Failure", failure: Reflect.get(value, "failure") };
  }
  throw new TypeError("expected Result");
};

export const asPair = (value: unknown): readonly [unknown, unknown] => {
  if (Array.isArray(value) && value.length >= 2) return [value[0], value[1]] as const;
  throw new TypeError("expected pair");
};

export const asTask = (value: unknown): (() => unknown) => {
  if (typeof value === "function") {
    // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- checked callable task
    return value as () => unknown;
  }
  throw new TypeError("expected task function");
};

/** Closes `child` when `parent` closes; `closeScope` closes it early. */
export const forkScope = (parent: Owner): Owner => {
  const child = new Owner(parent.defects);
  addTo(parent, (exit: Exit) => releaseChildScope(child, exit), true);
  return child;
};

function* releaseChildScope(scope: Owner, exit: Exit): Run {
  const closed = closeOwn(scope, exit);
  return raiseOf(isRun(closed) ? asExit(yield closed) : closed);
}

/** Closes a forked scope with `exit`, returning any finalizer failure. */
export function* closeScopeExit(scope: Owner, exit: Exit): Run {
  const closed = closeOwn(scope, exit);
  return isRun(closed) ? asExit(yield closed) : closed;
}

/** Interrupts and awaits `child` uninterruptibly. */
export function* stopFiber(child: Fiber): Run {
  const fiber = currentFiber();
  const depth = fiber.mask;
  fiber.mask = depth + 1;
  try {
    child.interrupt(fiber.id);
    yield awaitFiber(child);
  } finally {
    fiber.mask = depth;
  }
  return undefined;
}

/** Forks `task` with the caller's evidence; closing `scope` interrupts and awaits it. */
export const forkIn = (scope: Owner, task: () => unknown): Fiber => {
  const child = fork(task, currentCtx());
  addTo(scope, () => stopFiber(child), true);
  return child;
};

/** Closes a bracketed scope once its pull ends or fails, combining causes. */
function* finishBracket(forked: Owner, result: unknown, thrown: unknown, hasThrown: boolean): Run {
  const exit = hasThrown ? failed(causeOf(thrown)) : result instanceof Done ? succeeded(result.value) : succeeded(undefined);
  const closed = asExit(yield uninterruptible(() => closeScopeExit(forked, exit)));
  if (hasThrown) return raiseOf(finalize(exit, closed));
  if (closed.cause !== undefined) return raise(closed.cause);
  return result;
}

function* finishBracketCause(forked: Owner, cause: Cause): Run {
  const exit = failed(cause);
  const closed = asExit(yield uninterruptible(() => closeScopeExit(forked, exit)));
  return raiseOf(finalize(exit, closed));
}

function* pullBracketStep(forked: Owner, state: { closed: boolean }, first: unknown): Run {
  const exit = asExit(yield exitOf(() => first));
  if (exit.cause !== undefined) {
    state.closed = true;
    return yield finishBracketCause(forked, exit.cause);
  }
  if (exit.value instanceof Done) {
    state.closed = true;
    return yield finishBracket(forked, exit.value, undefined, false);
  }
  return exit.value;
}

function* failBracketInit(forked: Owner, cause: Cause): Run {
  return yield finishBracketCause(forked, cause);
}

/** Gives `f` a forked scope closed as soon as the resulting pull ends or fails. */
export const fromTransformBracket = (
  f: (upstream: Pull, scope: Owner, forked: Owner) => Pull,
): Channel =>
  fromTransform((upstream, scope) => {
    const forked = forkScope(scope);
    let p: Pull;
    try {
      p = f(upstream, scope, forked);
    } catch (thrown) {
      const c = causeOf(thrown);
      return () => failBracketInit(forked, c);
    }
    const state = { closed: false };
    return () => {
      if (state.closed) return p();
      let res: unknown;
      try {
        res = p();
      } catch (thrown) {
        state.closed = true;
        return finishBracketCause(forked, causeOf(thrown));
      }
      if (isStep(res)) return pullBracketStep(forked, state, res);
      if (res instanceof Done) {
        state.closed = true;
        const closed = closeOwn(forked, succeeded(res.value));
        if (isRun(closed)) return finishBracket(forked, res, undefined, false);
        if (closed.cause !== undefined) return raise(closed.cause);
      }
      return res;
    };
  });

/** A permit semaphore for bounding concurrent stream/channel operations. */
export class Semaphore {
  permits: number;
  readonly waiters: Array<() => void> = [];
  constructor(permits: number) {
    this.permits = permits;
  }
  tryTake(): boolean {
    if (this.permits > 0) {
      this.permits--;
      return true;
    }
    return false;
  }
  release(): void {
    const next = this.waiters.shift();
    if (next !== undefined) {
      schedule(next);
    } else {
      this.permits++;
    }
  }
}

export function* takePermit(sem: Semaphore): Run {
  if (sem.tryTake()) return undefined;
  let wake: (() => void) | undefined;
  try {
    yield new Suspend((resolve) => {
      wake = () => resolve(undefined);
      sem.waiters.push(wake);
      return () => {
        if (wake === undefined) return;
        const idx = sem.waiters.indexOf(wake);
        if (idx >= 0) sem.waiters.splice(idx, 1);
      };
    });
  } catch (thrown) {
    if (wake !== undefined && !sem.waiters.includes(wake)) {
      // Permit was transferred to us right as we were interrupted; pass it on.
      sem.release();
    }
    throw thrown;
  }
  return undefined;
}

/** Takes a permit from `sem`, or fails early if `watching` fails first. */
export function* takePermitOrFail(sem: Semaphore, watching: Fiber): Run {
  if (sem.tryTake()) return undefined;
  let took = false;
  let wake: (() => void) | undefined;
  let stopWatch: (() => void) | undefined;
  try {
    yield new Suspend((resolve, reject) => {
      let settled = false;
      wake = () => {
        if (settled) return;
        settled = true;
        took = true;
        stopWatch?.();
        resolve(undefined);
      };
      sem.waiters.push(wake);
      stopWatch = watching.observe((exit) => {
        if (settled) return;
        if (exit.cause !== undefined) {
          settled = true;
          if (wake !== undefined) {
            const idx = sem.waiters.indexOf(wake);
            if (idx >= 0) sem.waiters.splice(idx, 1);
          }
          reject(new Error("pulling failed"));
        }
      });
      return () => {
        settled = true;
        stopWatch?.();
        if (wake !== undefined) {
          const idx = sem.waiters.indexOf(wake);
          if (idx >= 0) sem.waiters.splice(idx, 1);
        }
      };
    });
  } catch (thrown) {
    if (took) sem.release();
    if (watching.exit?.cause !== undefined) return raise(watching.exit.cause);
    throw thrown;
  }
  return undefined;
}

function* serialStep(sem: Semaphore, p: Pull): Run {
  yield takePermit(sem);
  try {
    const raw = p();
    return isStep(raw) ? yield raw : raw;
  } finally {
    sem.release();
  }
}

/** Serializes concurrent pulls onto a single pull, one caller at a time. */
export const serial = (p: Pull): Pull => {
  const sem = new Semaphore(1);
  return () => serialStep(sem, p);
};

/** Pulls in the caller's captured evidence and owner, serialized across fibers. */
export const toPull = (self: Channel): Pull => {
  const ctx = currentCtx();
  const owner = ctx.owner ?? new Owner();
  const p = serial(toPullScoped(self, owner));
  return () => new Under(ctx, p);
};

// ---------------------------------------------------------------------------
// Running channels and streams
// ---------------------------------------------------------------------------

function* runSinkBody(self: RtStream, sink: RtSink, scope: Owner): Run {
  const pull = toPullScoped(self.ch, scope);
  const res = sink.transform(pull, scope);
  const end = asSinkEnd(isStep(res) ? yield res : res);
  return end.value;
}

/** Runs `sink` on `self` in a fresh scope closed with how the run ended. */
export function* runStreamWithSink(self: RtStream, sink: RtSink): Run {
  const fiber = currentFiber();
  const depth = fiber.mask;
  const scope = new Owner(currentOwner()?.defects);
  fiber.mask = depth + 1;
  try {
    const exit = asExit(yield exitOf(() => atMask(depth, () => runSinkBody(self, sink, scope))));
    const closed = close(scope, exit);
    return raiseOf(isRun(closed) ? asExit(yield closed) : closed);
  } finally {
    fiber.mask = depth;
  }
}

function* foldChannelLoop(pull: Pull, initial: unknown, f: (z: unknown, o: unknown) => unknown): Run {
  let state = initial;
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = pull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return state;
    state = f(state, item);
  }
}

export const runFoldChannel = (self: Channel, initial: unknown, f: (z: unknown, o: unknown) => unknown): Run =>
  runWith(self, (pull) => foldChannelLoop(pull, initial, f));

function* foldEffectChannelLoop(pull: Pull, initial: unknown, f: (z: unknown, o: unknown) => unknown): Run {
  let state = initial;
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = pull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return state;
    const next = f(state, item);
    state = isStep(next) ? yield next : next;
  }
}

export const runFoldEffectChannel = (self: Channel, initial: unknown, f: (z: unknown, o: unknown) => unknown): Run =>
  runWith(self, (pull) => foldEffectChannelLoop(pull, initial, f));

function* forEachChannelLoop(pull: Pull, f: (o: unknown) => unknown): Run {
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = pull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return item;
    const res = f(item);
    if (isStep(res)) yield res;
  }
}

export const runForEachChannel = (self: Channel, f: (o: unknown) => unknown): Run =>
  runWith(self, (pull) => forEachChannelLoop(pull, f));

function* forEachWhileChannelLoop(pull: Pull, f: (o: unknown) => unknown): Run {
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = pull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return undefined;
    const res = f(item);
    const cont = isStep(res) ? yield res : res;
    if (cont !== true) return undefined;
  }
}

export const runForEachWhileChannel = (self: Channel, f: (o: unknown) => unknown): Run =>
  runWith(self, (pull) => forEachWhileChannelLoop(pull, f));

function* drainChannelLoop(pull: Pull): Run {
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = pull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return item;
  }
}

export const runDrainChannel = (self: Channel): Run => runWith(self, drainChannelLoop);

function* collectChannelLoop(pull: Pull): Run {
  const out: Array<unknown> = [];
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = pull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return out;
    out.push(item);
  }
}

export const runCollectChannel = (self: Channel): Run => runWith(self, collectChannelLoop);

function* countChannelLoop(pull: Pull): Run {
  let n = 0;
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = pull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return n | 0;
    n = (n + 1) | 0;
  }
}

export const runCountChannel = (self: Channel): Run => runWith(self, countChannelLoop);

function* headChannelLoop(pull: Pull): Run {
  const raw = pull();
  const item = isStep(raw) ? yield raw : raw;
  return item instanceof Done ? none : some(item);
}

export const runHeadChannel = (self: Channel): Run => runWith(self, headChannelLoop);

function* lastChannelLoop(pull: Pull): Run {
  let found = false;
  let last: unknown;
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = pull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return found ? some(last) : none;
    last = item;
    found = true;
  }
}

export const runLastChannel = (self: Channel): Run => runWith(self, lastChannelLoop);

function* streamLatestLoop(pull: Pull, element: (value: unknown) => void): Run {
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = pull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return undefined;
    const chunk = asChunk(item);
    if (chunk.length > 0) element(chunk[chunk.length - 1]);
  }
}

/** Runs an rt `Stream` and delivers the last element of each chunk to `element` (used by `Atom.query_stream`). */
export const runStreamLatest = (stream: RtStream, element: (value: unknown) => void): Run =>
  runWith(stream.ch, (pull) => streamLatestLoop(pull, element));

// ---------------------------------------------------------------------------
// Helpers for options, causes, and internal broadcast hub
// ---------------------------------------------------------------------------

export type QueueStrategy = "suspend" | "dropping" | "sliding";

export interface BufferOptions {
  readonly capacity: Option<number>;
  readonly strategy: Option<Data>;
}

export interface SplitOptions extends BufferOptions {
  readonly replay: Option<number>;
}

export const strategyOf = (strategy: Option<Data>): QueueStrategy => {
  if (strategy._tag !== "Some") return "suspend";
  const name = constructorName(strategy.value._tag);
  if (name === "Dropping") return "dropping";
  if (name === "Sliding") return "sliding";
  return "suspend";
};

export const queueOfBuffer = (options: BufferOptions): Queue =>
  new Queue(options.capacity._tag === "Some" ? options.capacity.value : Infinity, strategyOf(options.strategy));

export const concurrencyOf = (n: Option<number>): number =>
  n._tag === "Some" ? Math.max(1, n.value) : Infinity;

export const haltStrategyOf = (strategy: Data): "left" | "right" | "both" | "either" => {
  const name = constructorName(strategy._tag);
  if (name === "Left") return "left";
  if (name === "Right") return "right";
  if (name === "Either") return "either";
  return "both";
};

export const cleanFailureCause = (cause: Cause): Cause =>
  hasRealDie(cause) ? stripSignals(cause) : cause;

export const firstTypedError = (cause: Cause): readonly [unknown] | undefined => {
  const c = cleanFailureCause(cause);
  if (hasRealDie(c)) return undefined;
  const r = c.reasons.find(isFail);
  return r === undefined ? undefined : [r.error];
};

export const cleanExitValue = (exit: Exit): Exit => cleanExit(exit);

/** Lightweight internal pub/sub hub supporting replay and per-subscriber queues for `broadcast`/`share`. */
export class BroadcastHub {
  readonly capacity: number;
  readonly strategy: QueueStrategy;
  readonly replayCap: number;
  readonly replayBuf: Array<unknown> = [];
  readonly subscribers = new Set<Queue>();
  ended = false;
  endCause: Cause | undefined = undefined;
  constructor(capacity: number, strategy: QueueStrategy, replayCap: number) {
    this.capacity = capacity;
    this.strategy = strategy;
    this.replayCap = Math.max(0, replayCap);
  }
  subscribe(scope: Owner): Queue {
    const q = new Queue(this.capacity, this.strategy);
    if (this.replayBuf.length > 0) q.offerAllNow(this.replayBuf);
    if (this.ended) {
      if (this.endCause !== undefined) q.failCause(this.endCause);
      else endQueue(q);
      return q;
    }
    this.subscribers.add(q);
    addTo(
      scope,
      () => {
        this.subscribers.delete(q);
        q.shutdown();
      },
      true,
    );
    return q;
  }
  recordReplay(value: unknown): void {
    if (this.replayCap <= 0) return;
    if (this.replayBuf.length >= this.replayCap) this.replayBuf.shift();
    this.replayBuf.push(value);
  }
  finish(cause: Cause | undefined): void {
    if (this.ended) return;
    this.ended = true;
    this.endCause = cause;
    for (const q of this.subscribers) {
      if (cause !== undefined) q.failCause(cause);
      else endQueue(q);
    }
    this.subscribers.clear();
  }
  shutdown(): void {
    if (this.ended) return;
    this.ended = true;
    for (const q of this.subscribers) q.shutdown();
    this.subscribers.clear();
  }
}

export function* publishHub(hub: BroadcastHub, value: unknown): Run {
  if (hub.ended) return false;
  hub.recordReplay(value);
  const subs = [...hub.subscribers];
  for (const q of subs) {
    if (hub.ended) return false;
    yield offerQueue(value)(q);
  }
  return true;
}

export { combine, empty, inside };
