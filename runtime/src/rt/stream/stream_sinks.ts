// Stream integration with sinks and channels: run, channel conversion and
// piping, transduce, aggregateWithin, groupedWithin, pipeThrough, tapSink,
// and peel.
import { type Option, none, some } from "../../core/data.ts";
import { type Cause, fail, raise } from "../cause.ts";
import { clock } from "../clock.ts";
import { raceFirst } from "../concurrency.ts";
import { type Duration, sleep } from "../duration.ts";
import {
  type Run,
  Suspend,
  asExit,
  atMask,
  currentFiber,
  currentOwner,
  exitOf,
  isRun,
  raiseOf,
} from "../fiber.ts";
import { Owner, addTo, close } from "../owner.ts";
import { Latch, await as latchAwait, close as latchClose, open as latchOpen } from "../effect/Latch.ts";
import { Queue, end as endQueue, offer as queueOffer } from "../effect/Queue.ts";
import { type Schedule, forever as scheduleForever, outOf, spaced } from "../effect/Schedule.ts";
import {
  type Channel,
  DONE_UNIT,
  Done,
  type Pull,
  type RtSink,
  RtStream,
  asChunk,
  asSinkEnd,
  channelOf,
  firstTypedError,
  forkIn,
  fromTransformBracket,
  haltPull,
  isStep,
  runStreamWithSink,
  sinkOf,
  streamOf,
  toPull,
  toPullScoped,
} from "./pull.ts";
import { channelConcatWith } from "./channel_core.ts";
import { channelEmpty, channelSucceed, fromQueue } from "./channel_sources.ts";
import { channelPipeTo, channelPipeToOrFail } from "./channel_pipeline.ts";
import { sinkToChannel, take as sinkTake } from "./sink.ts";
import {
  chunkStream,
  streamEmpty,
  streamFromPull,
  streamTransformPull,
  streamTransformPullBracket,
} from "./stream_core.ts";
import { streamConcat } from "./stream_slice.ts";

// ---------------------------------------------------------------------------
// Sinks, Channels, Transduce, AggregateWithin, GroupedWithin, TapSink, Peel
// ---------------------------------------------------------------------------

export const run =
  (sink: RtSink) =>
  (self: RtStream): Run =>
    runStreamWithSink(streamOf(self), sinkOf(sink));

export const toChannel = (self: RtStream): Channel => streamOf(self).ch;
export const fromChannel = (ch: Channel): RtStream => new RtStream(channelOf(ch));

export const pipeThroughChannel =
  (ch: Channel) =>
  (self: RtStream): RtStream =>
    new RtStream(channelPipeTo(streamOf(self).ch, channelOf(ch)));

export const pipeThroughChannelOrFail =
  (ch: Channel) =>
  (self: RtStream): RtStream =>
    new RtStream(channelPipeToOrFail(streamOf(self).ch, channelOf(ch)));

function* transduceUpstream(
  upstream: Pull,
  st: { done: Cause | undefined; ended: boolean; leftover: ReadonlyArray<unknown> | undefined },
): Run {
  if (st.leftover !== undefined) {
    const chunk = st.leftover;
    st.leftover = undefined;
    return chunk;
  }
  if (st.ended) return DONE_UNIT;
  const exit = asExit(yield exitOf(upstream));
  if (exit.cause !== undefined) {
    const typed = firstTypedError(exit.cause);
    if (typed !== undefined) {
      st.done = fail(typed[0]);
      return DONE_UNIT;
    }
    return raise(exit.cause);
  }
  if (exit.value instanceof Done) st.ended = true;
  return exit.value;
}

function* transducePull(
  sink: RtSink,
  upstream: Pull,
  scope: Owner,
  st: { done: Cause | undefined; ended: boolean; leftover: ReadonlyArray<unknown> | undefined },
): Run {
  if (st.done !== undefined) return raise(st.done);
  if (st.ended && st.leftover === undefined) return DONE_UNIT;
  const res = sink.transform(() => transduceUpstream(upstream, st), scope);
  const end = asSinkEnd(isStep(res) ? yield res : res);
  if (end.leftover !== undefined && end.leftover.length > 0) st.leftover = end.leftover;
  return [end.value];
}

export const transduce =
  (sink: RtSink) =>
  (self: RtStream): RtStream => {
    const k = sinkOf(sink);
    return streamTransformPull(streamOf(self), (upstream, scope) => {
      const st = {
        done: undefined as Cause | undefined,
        ended: false,
        leftover: undefined as ReadonlyArray<unknown> | undefined,
      };
      return () => transducePull(k, upstream, scope, st);
    });
  };

const SCHEDULE_STEPPED: object = /*#__PURE__*/ Object.freeze({ kind: "stream/scheduleStepped" });

interface AggWithinState {
  readonly pullLatch: Latch;
  readonly hasInput: Latch;
  readonly buffer: Queue;
  scheduleTime: number;
  openedAt: number;
  lastOutput: Option<unknown>;
  leftover: ReadonlyArray<unknown> | undefined;
  bufferDone: boolean;
  bufferCause: Cause | undefined;
}

function* aggBufferProducer(pull: Pull, st: AggWithinState): Run {
  const exit = asExit(yield exitOf(() => aggBufferLoop(pull, st)));
  st.bufferDone = true;
  if (exit.cause !== undefined) {
    st.bufferCause = exit.cause;
    st.buffer.failCause(exit.cause);
  } else {
    endQueue(st.buffer);
  }
  return undefined;
}

function* aggBufferLoop(pull: Pull, st: AggWithinState): Run {
  for (;;) {
    yield latchAwait(st.pullLatch);
    const raw = pull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return undefined;
    latchClose(st.pullLatch);
    yield queueOffer(item)(st.buffer);
  }
}

function* aggStepToBuffer(
  step: (now: number, input: unknown) => Run,
  st: AggWithinState,
): Run {
  yield latchAwait(st.hasInput);
  const [, delay, done] = outOf(yield step(st.scheduleTime, st.lastOutput));
  if (done) {
    endQueue(st.buffer);
  } else {
    yield sleep(delay);
    yield queueOffer(SCHEDULE_STEPPED)(st.buffer);
  }
  return yield new Suspend(() => undefined);
}

function* aggSinkUpstream(st: AggWithinState, takePull: Pull): Run {
  const clk = clock();
  const markInput = (chunk: unknown): unknown => {
    if (latchOpen(st.hasInput)) st.openedAt = clk.millis();
    return chunk;
  };
  if (st.leftover !== undefined) {
    const chunk = st.leftover;
    st.leftover = undefined;
    return markInput(chunk);
  }
  if (!st.bufferDone) latchOpen(st.pullLatch);
  const raw = takePull();
  const item = isStep(raw) ? yield raw : raw;
  if (item instanceof Done) return item;
  if (item === SCHEDULE_STEPPED) return DONE_UNIT;
  return markInput(item);
}

function* aggRunSink(
  sink: RtSink,
  scope: Owner,
  st: AggWithinState,
  takePull: Pull,
): Run {
  const clk = clock();
  const res = sink.transform(() => aggSinkUpstream(st, takePull), scope);
  const end = asSinkEnd(isStep(res) ? yield res : res);
  if (st.hasInput.isOpen) {
    st.scheduleTime += clk.millis() - st.openedAt;
  } else if (st.bufferDone) {
    return DONE_UNIT;
  }
  st.lastOutput = some(end.value);
  if (end.leftover !== undefined && end.leftover.length > 0) st.leftover = end.leftover;
  return [end.value];
}

function* aggPull(
  sink: RtSink,
  scope: Owner,
  step: (now: number, input: unknown) => Run,
  st: AggWithinState,
  takePull: Pull,
): Run {
  const pending = st.leftover !== undefined;
  if (st.bufferDone && !pending) {
    if (st.bufferCause !== undefined) return raise(st.bufferCause);
    return DONE_UNIT;
  }
  latchClose(st.hasInput);
  if (!st.bufferDone) {
    return yield raceFirst(
      () => aggRunSink(sink, scope, st, takePull),
      () => aggStepToBuffer(step, st),
    );
  }
  return yield aggRunSink(sink, scope, st, takePull);
}

export const streamAggregateWithin = (
  self: RtStream,
  sink: RtSink,
  s: Schedule,
): RtStream =>
  new RtStream(
    fromTransformBracket((_upstream, outer, scope) => {
      const pull = toPullScoped(self.ch, outer);
      const buffer = new Queue(0, "suspend");
      addTo(scope, () => {
        buffer.shutdown();
      }, true);
      const st: AggWithinState = {
        pullLatch: new Latch(false),
        hasInput: new Latch(false),
        buffer,
        scheduleTime: clock().millis(),
        openedAt: 0,
        lastOutput: none,
        leftover: undefined,
        bufferDone: false,
        bufferCause: undefined,
      };
      forkIn(scope, () => aggBufferProducer(pull, st));
      const step = s.start();
      const takePull = fromQueue(buffer).transform(haltPull, scope);
      return () => aggPull(sink, scope, step, st, takePull);
    }),
  );

export const aggregate =
  (sink: RtSink) =>
  (self: RtStream): RtStream =>
    streamAggregateWithin(streamOf(self), sinkOf(sink), scheduleForever);

export const aggregateWithin =
  (sink: RtSink, s: Schedule) =>
  (self: RtStream): RtStream =>
    streamAggregateWithin(streamOf(self), sinkOf(sink), s);

export const groupedWithin =
  (n: number, d: Duration) =>
  (self: RtStream): RtStream =>
    streamAggregateWithin(streamOf(self), sinkTake(Math.max(1, n | 0)), spaced(d));

export const pipeThrough =
  (sink: RtSink) =>
  (self: RtStream): RtStream => {
    const piped = channelPipeToOrFail(streamOf(self).ch, sinkToChannel(sinkOf(sink)));
    return new RtStream(
      channelConcatWith(piped, (d) => {
        const end = asSinkEnd(d);
        return end.leftover !== undefined && end.leftover.length > 0
          ? channelSucceed(end.leftover)
          : channelEmpty;
      }),
    );
  };

interface TapSinkState {
  readonly upstreamLatch: Latch;
  readonly sinkLatch: Latch;
  chunk: ReadonlyArray<unknown> | undefined;
  causeSink: Cause | undefined;
  sinkDone: boolean;
  streamDone: boolean;
}

function* tapSinkUpstream(st: TapSinkState): Run {
  yield latchAwait(st.upstreamLatch);
  const arr = st.chunk;
  const ended = st.streamDone;
  st.chunk = undefined;
  if (arr === undefined) return DONE_UNIT;
  if (!ended) latchClose(st.upstreamLatch);
  latchOpen(st.sinkLatch);
  return arr;
}

function* tapSinkRunner(sink: RtSink, scope: Owner, st: TapSinkState): Run {
  const exit = asExit(yield exitOf(() => sink.transform(() => tapSinkUpstream(st), scope)));
  st.sinkDone = true;
  if (exit.cause !== undefined) st.causeSink = exit.cause;
  latchOpen(st.sinkLatch);
  return undefined;
}

function* tapSinkPull(pull: Pull, st: TapSinkState): Run {
  if (st.causeSink !== undefined) return raise(st.causeSink);
  if (st.sinkDone) {
    const raw = pull();
    return isStep(raw) ? yield raw : raw;
  }
  const raw = pull();
  const item = isStep(raw) ? yield raw : raw;
  if (st.causeSink !== undefined) return raise(st.causeSink);
  if (st.sinkDone) return item;
  if (item instanceof Done) {
    st.streamDone = true;
  } else {
    st.chunk = asChunk(item);
  }
  latchClose(st.sinkLatch);
  latchOpen(st.upstreamLatch);
  yield latchAwait(st.sinkLatch);
  if (item instanceof Done) {
    if (st.causeSink !== undefined) return raise(st.causeSink);
    return item;
  }
  return item;
}

export const tapSink =
  (sink: RtSink) =>
  (self: RtStream): RtStream => {
    const k = sinkOf(sink);
    return streamTransformPullBracket(streamOf(self), (pull, _outer, scope) => {
      const st: TapSinkState = {
        upstreamLatch: new Latch(false),
        sinkLatch: new Latch(false),
        chunk: undefined,
        causeSink: undefined,
        sinkDone: false,
        streamDone: false,
      };
      forkIn(scope, () => tapSinkRunner(k, scope, st));
      return () => tapSinkPull(pull, st);
    });
  };

function* peelPullStep(
  originalPull: Pull,
  st: { failed: boolean },
): Run {
  const exit = asExit(yield exitOf(originalPull));
  if (exit.cause !== undefined) {
    st.failed = true;
    return raise(exit.cause);
  }
  if (exit.value instanceof Done) st.failed = true;
  return exit.value;
}

function* peelStep(sink: RtSink, self: RtStream): Run {
  const originalPull = toPull(self.ch);
  const st = { failed: false };
  const trackedPull: Pull = () => peelPullStep(originalPull, st);
  const fiber = currentFiber();
  const depth = fiber.mask;
  const scope = new Owner(currentOwner()?.defects);
  fiber.mask = depth + 1;
  let endVal;
  try {
    const exit = asExit(
      yield exitOf(() => atMask(depth, () => sink.transform(trackedPull, scope))),
    );
    const closed = close(scope, exit);
    endVal = asSinkEnd(raiseOf(isRun(closed) ? asExit(yield closed) : closed));
  } finally {
    fiber.mask = depth;
  }
  let rest = st.failed ? streamEmpty : streamFromPull(() => originalPull);
  if (endVal.leftover !== undefined && endVal.leftover.length > 0) {
    rest = streamConcat(chunkStream(endVal.leftover), rest);
  }
  return [endVal.value, rest] as const;
}

export const peel =
  (sink: RtSink) =>
  (self: RtStream): Run =>
    peelStep(sinkOf(sink), streamOf(self));
