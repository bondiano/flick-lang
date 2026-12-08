// Concurrent Channel combinators: merge, mergeAll, switchMap,
// interruptWhen, and haltWhen.
import { type Option } from "../../core/data.ts";
import { combine, raise, succeeded } from "../cause.ts";
import {
  type Fiber,
  type Run,
  asExit,
  awaitFiber,
  currentCtx,
  currentFiber,
  exitOf,
  fork,
  raiseOf,
  yieldNow,
} from "../fiber.ts";
import { type Owner, addTo, finalize } from "../owner.ts";
import { Latch, await as latchAwait, close as latchClose, open as latchOpen } from "../effect/Latch.ts";
import { Queue, end as endQueue, offer as queueOffer } from "../effect/Queue.ts";
import {
  type Channel,
  Done,
  type Pull,
  Semaphore,
  channelOf,
  closeScopeExit,
  concurrencyOf,
  doneOf,
  forkIn,
  forkScope,
  fromPull,
  fromTransformBracket,
  haltPull,
  isStep,
  serial,
  stopFiber,
  takePermit,
  takePermitOrFail,
} from "./pull.ts";
import { fromEffectDrain, fromQueue } from "./channel_sources.ts";
import { channelMap } from "./channel_core.ts";

// ---------------------------------------------------------------------------
// Concurrent merge, mergeAll, switchMap, interruptWhen, haltWhen
// ---------------------------------------------------------------------------

interface MergeState {
  ended: number;
  doneValue: unknown;
  hasDone: boolean;
}

function* runMergeSide(
  side: "left" | "right",
  channel: Channel,
  upstream: Pull,
  sideScope: Owner,
  q: Queue,
  strategy: "left" | "right" | "both" | "either",
  state: MergeState,
): Run {
  let sideDone: Done | undefined;
  const exit = asExit(
    yield exitOf(() => runMergeSideLoop(channel, upstream, sideScope, q, (d) => { sideDone = d; })),
  );
  const fiber = currentFiber();
  const depth = fiber.mask;
  fiber.mask = depth + 1;
  try {
    const closeExitVal = exit.cause !== undefined ? exit : succeeded(sideDone?.value);
    const closed = asExit(yield closeScopeExit(sideScope, closeExitVal));
    const finalCause =
      exit.cause !== undefined
        ? finalize(exit, closed).cause
        : closed.cause;
    state.ended++;
    const both = state.ended === 2;
    if (finalCause !== undefined) {
      q.failCause(finalCause);
    } else if (strategy === "either" || strategy === side || (strategy === "both" && both)) {
      if (!state.hasDone) {
        state.hasDone = true;
        state.doneValue = sideDone?.value;
      }
      endQueue(q);
    }
  } finally {
    fiber.mask = depth;
  }
  return undefined;
}

function* runMergeSideLoop(
  channel: Channel,
  upstream: Pull,
  sideScope: Owner,
  q: Queue,
  setDone: (d: Done) => void,
): Run {
  const pull = channel.transform(upstream, sideScope);
  for (;;) {
    const raw = pull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) {
      setDone(item);
      return undefined;
    }
    yield queueOffer(item)(q);
  }
}

function* pullMergeQueue(takePull: Pull, state: MergeState): Run {
  const raw = takePull();
  const item = isStep(raw) ? yield raw : raw;
  if (item instanceof Done) return doneOf(state.doneValue);
  return item;
}

export const channelMerge = (
  left: Channel,
  right: Channel,
  strategy: "left" | "right" | "both" | "either",
): Channel =>
  fromTransformBracket((upstream, _scope, forked) => {
    const q = new Queue(0, "suspend");
    addTo(forked, () => {
      q.shutdown();
    }, true);
    const sharedUp = serial(upstream);
    const state: MergeState = { ended: 0, doneValue: undefined, hasDone: false };
    forkIn(forked, () => runMergeSide("left", left, sharedUp, forkScope(forked), q, strategy, state));
    forkIn(forked, () => runMergeSide("right", right, sharedUp, forkScope(forked), q, strategy, state));
    const takePull = fromQueue(q).transform(haltPull, forked);
    return () => pullMergeQueue(takePull, state);
  });

interface MergeAllState {
  readonly fibers: Array<Fiber>;
  readonly permits: Semaphore | undefined;
  readonly doneLatch: Latch;
  readonly q: Queue;
  readonly n: number;
  pulling: Fiber | undefined;
  doneValue: unknown;
}

function* mergeAllChildRun(
  childPull: Pull,
  childScope: Owner,
  st: MergeAllState,
  selfRef: { fiber: Fiber | undefined },
): Run {
  let childDone: Done | undefined;
  const exit = asExit(
    yield exitOf(() => mergeAllChildLoop(childPull, st.q, (d) => { childDone = d; })),
  );
  const fiber = currentFiber();
  const depth = fiber.mask;
  fiber.mask = depth + 1;
  try {
    const closeExitVal = exit.cause !== undefined ? exit : succeeded(childDone?.value);
    const closed = asExit(yield closeScopeExit(childScope, closeExitVal));
    const idx = selfRef.fiber === undefined ? -1 : st.fibers.indexOf(selfRef.fiber);
    if (idx < 0) return undefined;
    const failure =
      exit.cause !== undefined && closed.cause !== undefined
        ? combine(exit.cause, closed.cause)
        : exit.cause ?? closed.cause;
    if (failure !== undefined) st.q.failCause(failure);
    st.fibers.splice(idx, 1);
    st.permits?.release();
    if (st.fibers.length === 0) latchOpen(st.doneLatch);
  } finally {
    fiber.mask = depth;
  }
  return undefined;
}

function* mergeAllChildLoop(childPull: Pull, q: Queue, setDone: (d: Done) => void): Run {
  for (;;) {
    const raw = childPull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) {
      setDone(item);
      return undefined;
    }
    yield yieldNow();
    yield queueOffer(item)(q);
  }
}

function* mergeAllStartChild(
  ch: Channel,
  upstream: Pull,
  forked: Owner,
  st: MergeAllState,
): Run {
  const childScope = forkScope(forked);
  const childPull = ch.transform(upstream, childScope);
  while (st.fibers.length >= st.n) {
    const oldest = st.fibers.shift();
    if (st.fibers.length === 0) latchOpen(st.doneLatch);
    if (oldest !== undefined) yield stopFiber(oldest);
  }
  const selfRef: { fiber: Fiber | undefined } = { fiber: undefined };
  latchClose(st.doneLatch);
  const f = fork(() => mergeAllChildRun(childPull, childScope, st, selfRef), currentCtx());
  selfRef.fiber = f;
  st.fibers.push(f);
  return undefined;
}

function* mergeAllPullOne(pull: Pull): Run {
  const raw = pull();
  return isStep(raw) ? yield raw : raw;
}

function* mergeAllDriverLoop(
  pull: Pull,
  upstream: Pull,
  forked: Owner,
  st: MergeAllState,
): Run {
  for (;;) {
    st.pulling = undefined;
    if (st.permits !== undefined) {
      if (st.fibers.length < st.n) {
        yield takePermit(st.permits);
      } else {
        st.pulling = fork(() => mergeAllPullOne(pull), currentCtx());
        yield takePermitOrFail(st.permits, st.pulling);
      }
    }
    let chVal: unknown;
    if (st.pulling === undefined) {
      const raw = pull();
      chVal = isStep(raw) ? yield raw : raw;
    } else {
      const p = st.pulling;
      st.pulling = undefined;
      const exit = asExit(yield exitOf(() => waitFiberValue(p)));
      if (exit.cause !== undefined) return raise(exit.cause);
      chVal = exit.value;
    }
    if (chVal instanceof Done) {
      st.doneValue = chVal.value;
      return chVal;
    }
    yield mergeAllStartChild(channelOf(chVal), upstream, forked, st);
  }
}

function* waitFiberValue(f: Fiber): Run {
  const exit = asExit(yield awaitFiber(f));
  return raiseOf(exit);
}

function* mergeAllDriver(
  pull: Pull,
  upstream: Pull,
  forked: Owner,
  st: MergeAllState,
): Run {
  try {
    const exit = asExit(yield exitOf(() => mergeAllDriverLoop(pull, upstream, forked, st)));
    if (exit.cause === undefined) {
      yield latchAwait(st.doneLatch);
      endQueue(st.q);
    } else {
      st.q.failCause(exit.cause);
    }
  } finally {
    const left = [...st.fibers];
    if (st.pulling !== undefined) left.push(st.pulling);
    for (const f of left) yield stopFiber(f);
  }
  return undefined;
}

function* pullMergeAllQueue(takePull: Pull, st: MergeAllState): Run {
  const raw = takePull();
  const item = isStep(raw) ? yield raw : raw;
  if (item instanceof Done) return doneOf(st.doneValue);
  return item;
}

export const channelMergeAll = (
  channels: Channel,
  concurrency: number,
  bufferSize: number,
  switching: boolean,
): Channel =>
  fromTransformBracket((upstream, scope, forked) => {
    const n = Math.max(1, concurrency);
    const st: MergeAllState = {
      fibers: [],
      permits: switching ? undefined : new Semaphore(n),
      doneLatch: new Latch(true),
      q: new Queue(bufferSize, "suspend"),
      n,
      pulling: undefined,
      doneValue: undefined,
    };
    addTo(forked, () => {
      st.q.shutdown();
    }, true);
    const sharedUp = serial(upstream);
    const pull = channels.transform(sharedUp, scope);
    forkIn(forked, () => mergeAllDriver(pull, sharedUp, forked, st));
    const takePull = fromQueue(st.q).transform(haltPull, forked);
    return () => pullMergeAllQueue(takePull, st);
  });

function* interruptDoneTask(task: () => unknown): Run {
  const res = task();
  return doneOf(isStep(res) ? yield res : res);
}

export const channelInterruptWhen = (self: Channel, task: () => unknown): Channel => {
  const right = fromPull(() => () => interruptDoneTask(task));
  return channelMerge(self, right, "either");
};

export const channelHaltWhen = (self: Channel, task: () => unknown): Channel =>
  fromTransformBracket((upstream, scope, forked) => {
    const pull = self.transform(upstream, scope);
    const watcher = forkIn(forked, task);
    return () => {
      if (watcher.exit === undefined) return pull();
      if (watcher.exit.cause !== undefined) return raise(watcher.exit.cause);
      return doneOf(watcher.exit.value);
    };
  });

// ---------------------------------------------------------------------------
// Flick bindings
// ---------------------------------------------------------------------------

export const interruptWhen =
  (task: () => unknown) =>
  (self: Channel): Channel =>
    channelInterruptWhen(self, task);

export const haltWhen =
  (task: () => unknown) =>
  (self: Channel): Channel =>
    channelHaltWhen(self, task);

export const mergeEffect =
  (task: () => unknown) =>
  (self: Channel): Channel =>
    channelMerge(self, fromEffectDrain(task), "left");

export const flickMerge =
  (haltStrategy: "left" | "right" | "both" | "either", right: Channel) =>
  (left: Channel): Channel =>
    channelMerge(left, right, haltStrategy);

interface MergeAllOptions {
  readonly concurrency: Option<number>;
  readonly bufferSize: Option<number>;
  readonly switch: boolean;
}

export const flickMergeAll =
  (options: MergeAllOptions) =>
  (channels: Channel): Channel =>
    channelMergeAll(
      channels,
      concurrencyOf(options.concurrency),
      options.bufferSize._tag === "Some" ? options.bufferSize.value : 16,
      options.switch,
    );

export const switchMap =
  (f: (o: unknown) => Channel) =>
  (self: Channel): Channel =>
    channelMergeAll(channelMap(self, f), 1, 16, true);
