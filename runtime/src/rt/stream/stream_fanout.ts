// Stream fan-out and splitting combinators: broadcast, share, partition,
// and groupBy.
import { type Option, type Result, equals } from "../../core/data.ts";
import { succeeded } from "../cause.ts";
import { type Duration, durationHooks, sleep } from "../duration.ts";
import { type Fiber, type Run, asExit, awaitFiber, currentOwner, exitOf, raiseOf } from "../fiber.ts";
import { type Owner, addTo } from "../owner.ts";
import { Queue, end as endQueue, offer as queueOffer, offerAll as queueOfferAll } from "../effect/Queue.ts";
import {
  BroadcastHub,
  DEFAULT_CHUNK_SIZE,
  Done,
  type Pull,
  RtStream,
  type SplitOptions,
  asChunk,
  asPair,
  asQueue,
  asResult,
  closeScopeExit,
  forkIn,
  forkScope,
  fromTransform,
  haltPull,
  isStep,
  publishHub,
  runForEachChannel,
  strategyOf,
  streamOf,
  toPullScoped,
} from "./pull.ts";
import { fromQueue, fromQueueArray } from "./channel_sources.ts";
import { channelOnExit } from "./channel_control.ts";
import { streamMapEffectSeq } from "./stream_basic.ts";
import { streamTransformPullBracket } from "./stream_core.ts";
import { ScopeFibers } from "./stream_slice.ts";

// ---------------------------------------------------------------------------
// Broadcast and Share
// ---------------------------------------------------------------------------

const makeHub = (options: SplitOptions): BroadcastHub =>
  new BroadcastHub(
    options.capacity._tag === "Some" ? options.capacity.value : Infinity,
    strategyOf(options.strategy),
    options.replay._tag === "Some" ? options.replay.value : 0,
  );

function* runIntoHub(self: RtStream, hub: BroadcastHub): Run {
  const exit = asExit(
    yield exitOf(() => runForEachChannel(self.ch, (chunk) => publishHub(hub, chunk))),
  );
  hub.finish(exit.cause);
  return undefined;
}

const streamFromHub = (hub: BroadcastHub): RtStream =>
  new RtStream(
    fromTransform((_upstream, scope) => {
      const q = hub.subscribe(scope);
      return fromQueue(q).transform(haltPull, scope);
    }),
  );

export const flickBroadcast =
  (options: SplitOptions) =>
  (self: RtStream): RtStream => {
    const owner = currentOwner();
    if (owner === undefined) throw new Error("Stream.broadcast requires a scope");
    const hub = makeHub(options);
    addTo(owner, () => {
      hub.shutdown();
    }, true);
    forkIn(owner, () => runIntoHub(streamOf(self), hub));
    return streamFromHub(hub);
  };

export const flickBroadcastN =
  (n: number, options: SplitOptions) =>
  (self: RtStream): Array<RtStream> => {
    const owner = currentOwner();
    if (owner === undefined) throw new Error("Stream.broadcast_n requires a scope");
    const count = Math.max(0, n | 0);
    const hub = makeHub(options);
    addTo(owner, () => {
      hub.shutdown();
    }, true);
    const out: Array<RtStream> = [];
    for (let i = 0; i < count; i++) {
      const subScope = forkScope(owner);
      const q = hub.subscribe(subScope);
      const ch = channelOnExit(fromQueue(q), (exit) => closeScopeExit(subScope, exit));
      out.push(new RtStream(ch));
    }
    forkIn(owner, () => runIntoHub(streamOf(self), hub));
    return out;
  };

interface SharedState {
  stream: RtStream | undefined;
  scope: Owner | undefined;
  refs: number;
  version: number;
}

function* releaseShared(r: SharedState): Run {
  const scope = r.scope;
  r.stream = undefined;
  r.scope = undefined;
  if (scope !== undefined) yield closeScopeExit(scope, succeeded(undefined));
  return undefined;
}

function* delayedReleaseShared(r: SharedState, ttl: Duration, version: number): Run {
  yield sleep(ttl);
  if (r.refs === 0 && r.version === version) {
    yield releaseShared(r);
  }
  return undefined;
}

export const flickShare =
  (options: SplitOptions, idleTimeToLive: Option<Duration>) =>
  (self: RtStream): RtStream => {
    const parent = currentOwner();
    if (parent === undefined) throw new Error("Stream.share requires a scope");
    const source = streamOf(self);
    const hasTtl = idleTimeToLive._tag === "Some" && durationHooks.millis(idleTimeToLive.value) > 0;
    const ttl = idleTimeToLive._tag === "Some" ? idleTimeToLive.value : undefined;
    const r: SharedState = { stream: undefined, scope: undefined, refs: 0, version: 0 };
    addTo(parent, () => releaseShared(r), true);
    return new RtStream(
      fromTransform((upstream, scope) => {
        if (r.stream === undefined) {
          r.scope = forkScope(parent);
          const hub = makeHub(options);
          addTo(r.scope, () => {
            hub.shutdown();
          }, true);
          forkIn(r.scope, () => runIntoHub(source, hub));
          r.stream = streamFromHub(hub);
        }
        r.refs++;
        r.version++;
        const stream = r.stream;
        addTo(
          scope,
          () => {
            r.refs--;
            if (r.refs > 0) return undefined;
            if (!hasTtl || ttl === undefined) return releaseShared(r);
            const ver = r.version;
            forkIn(parent, () => delayedReleaseShared(r, ttl, ver));
            return undefined;
          },
          true,
        );
        return stream.ch.transform(upstream, scope);
      }),
    );
  };

// ---------------------------------------------------------------------------
// Partition and GroupBy
// ---------------------------------------------------------------------------

const streamFromQueueShutdown = (q: Queue): RtStream =>
  new RtStream(
    fromTransform((_upstream, scope) => {
      addTo(scope, () => {
        q.shutdown();
      }, true);
      return fromQueueArray(q).transform(haltPull, scope);
    }),
  );

function* partitionProducerLoop(
  pull: Pull,
  filterFn: (a: unknown) => Result<unknown, unknown>,
  passes: Queue,
  fails: Queue,
  fibers: ScopeFibers,
): Run {
  for (;;) {
    const raw = pull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return undefined;
    const chunk = asChunk(item);
    const sat: Array<unknown> = [];
    const exc: Array<unknown> = [];
    for (let i = 0; i < chunk.length; i++) {
      const r = filterFn(chunk[i]);
      if (r._tag === "Success") sat.push(r.success);
      else exc.push(r.failure);
    }
    let passingFiber: Fiber | undefined;
    if (sat.length > 0) {
      const left = passes.offerAllNow(sat);
      if (left.length > 0) {
        passingFiber = fibers.fork(() => queueOfferAll(left)(passes));
      }
    }
    if (exc.length > 0) {
      const left = fails.offerAllNow(exc);
      if (left.length > 0) yield queueOfferAll(left)(fails);
    }
    if (passingFiber !== undefined) {
      raiseOf(asExit(yield awaitFiber(passingFiber)));
    }
  }
}

function* partitionProducer(
  pull: Pull,
  filterFn: (a: unknown) => Result<unknown, unknown>,
  passes: Queue,
  fails: Queue,
  fibers: ScopeFibers,
): Run {
  const exit = asExit(
    yield exitOf(() => partitionProducerLoop(pull, filterFn, passes, fails, fibers)),
  );
  if (exit.cause === undefined) {
    endQueue(passes);
    endQueue(fails);
  } else {
    passes.failCause(exit.cause);
    fails.failCause(exit.cause);
  }
  return undefined;
}

const makePartitionQueues = (
  self: RtStream,
  filterFn: (a: unknown) => Result<unknown, unknown>,
  capacity: number,
): readonly [Queue, Queue] => {
  const scope = currentOwner();
  if (scope === undefined) throw new Error("Stream.partition requires a scope");
  const pull = toPullScoped(self.ch, scope);
  const passes = new Queue(capacity, "suspend");
  const fails = new Queue(capacity, "suspend");
  const fibers = new ScopeFibers(scope);
  forkIn(scope, () => partitionProducer(pull, filterFn, passes, fails, fibers));
  return [passes, fails] as const;
};

export const partition =
  (filterFn: (a: unknown) => Result<unknown, unknown>) =>
  (self: RtStream): readonly [RtStream, RtStream] => {
    const [p, f] = makePartitionQueues(streamOf(self), filterFn, 16);
    return [streamFromQueueShutdown(p), streamFromQueueShutdown(f)] as const;
  };

export const partitionEffect =
  (filterFn: (a: unknown) => unknown) =>
  (self: RtStream): readonly [RtStream, RtStream] => {
    const results = streamMapEffectSeq(streamOf(self), filterFn);
    const [p, f] = makePartitionQueues(results, asResult, DEFAULT_CHUNK_SIZE);
    return [streamFromQueueShutdown(p), streamFromQueueShutdown(f)] as const;
  };

export const partitionQueue =
  (filterFn: (a: unknown) => Result<unknown, unknown>) =>
  (self: RtStream): readonly [Queue, Queue] =>
    makePartitionQueues(streamOf(self), filterFn, DEFAULT_CHUNK_SIZE);

interface GroupState {
  readonly keys: Array<unknown>;
  readonly queues: Array<Queue>;
}

const getGroupQueue = (g: GroupState, k: unknown): Queue | undefined => {
  for (let i = 0; i < g.keys.length; i++) {
    if (equals(g.keys[i], k)) return g.queues[i];
  }
  return undefined;
};

function* groupByProducer(
  pull: Pull,
  out: Queue,
  g: GroupState,
  processChunk: (chunk: ReadonlyArray<unknown>, getOrAdd: (k: unknown) => Run) => Run,
): Run {
  const getOrAdd = (k: unknown): Run => getOrAddGroup(g, out, k);
  const exit = asExit(yield exitOf(() => groupByLoop(pull, processChunk, getOrAdd)));
  if (exit.cause === undefined) endQueue(out);
  else out.failCause(exit.cause);
  return undefined;
}

function* getOrAddGroup(g: GroupState, out: Queue, k: unknown): Run {
  const existing = getGroupQueue(g, k);
  if (existing !== undefined) return existing;
  const q = new Queue(DEFAULT_CHUNK_SIZE, "suspend");
  g.keys.push(k);
  g.queues.push(q);
  yield queueOffer([k, streamFromQueueShutdown(q)])(out);
  return q;
}

function* groupByLoop(
  pull: Pull,
  processChunk: (chunk: ReadonlyArray<unknown>, getOrAdd: (k: unknown) => Run) => Run,
  getOrAdd: (k: unknown) => Run,
): Run {
  for (;;) {
    const raw = pull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return undefined;
    yield processChunk(asChunk(item), getOrAdd);
  }
}

const streamGroupBy = (
  self: RtStream,
  processChunk: (chunk: ReadonlyArray<unknown>, getOrAdd: (k: unknown) => Run) => Run,
): RtStream =>
  streamTransformPullBracket(self, (pull, scope, forked) => {
    const out = new Queue(Infinity, "suspend");
    addTo(scope, () => {
      out.shutdown();
    }, true);
    const g: GroupState = { keys: [], queues: [] };
    addTo(
      forked,
      () => {
        for (const q of g.queues) endQueue(q);
      },
      true,
    );
    forkIn(scope, () => groupByProducer(pull, out, g, processChunk));
    return fromQueueArray(out).transform(haltPull, scope);
  });

function* groupByChunkEffect(
  f: (a: unknown) => unknown,
  chunk: ReadonlyArray<unknown>,
  getOrAdd: (k: unknown) => Run,
): Run {
  for (let i = 0; i < chunk.length; i++) {
    const r = f(chunk[i]);
    const pair = asPair(isStep(r) ? yield r : r);
    const q = asQueue(yield getOrAdd(pair[0]));
    yield queueOffer(pair[1])(q);
  }
  return undefined;
}

function* groupByChunkKey(
  f: (a: unknown) => unknown,
  chunk: ReadonlyArray<unknown>,
  getOrAdd: (k: unknown) => Run,
): Run {
  const keys: Array<unknown> = [];
  const vals: Array<Array<unknown>> = [];
  for (let i = 0; i < chunk.length; i++) {
    const a = chunk[i];
    const k = f(a);
    let idx = -1;
    for (let j = 0; j < keys.length; j++) {
      if (equals(keys[j], k)) {
        idx = j;
        break;
      }
    }
    if (idx < 0) {
      keys.push(k);
      vals.push([a]);
    } else {
      vals[idx]?.push(a);
    }
  }
  for (let i = 0; i < keys.length; i++) {
    const q = asQueue(yield getOrAdd(keys[i]));
    yield queueOfferAll(vals[i] ?? [])(q);
  }
  return undefined;
}

export const groupBy =
  (f: (a: unknown) => unknown) =>
  (self: RtStream): RtStream =>
    streamGroupBy(streamOf(self), (chunk, getOrAdd) => groupByChunkEffect(f, chunk, getOrAdd));

export const groupByKey =
  (f: (a: unknown) => unknown) =>
  (self: RtStream): RtStream =>
    streamGroupBy(streamOf(self), (chunk, getOrAdd) => groupByChunkKey(f, chunk, getOrAdd));
