// Sink combinators: channel interop, mapping, flatMap, unwrap, timing,
// services, error recovery, and lifecycle hooks.
import { type Option, none, some } from "../../core/data.ts";
import { type Cause, type Exit, fail, raise, succeeded, unwinds } from "../cause.ts";
import { clock } from "../clock.ts";
import { fromNanos } from "../duration.ts";
import {
  type Run,
  Under,
  asExit,
  chunkShouldYield,
  currentCtx,
  exitOf,
  extend,
  uninterruptible,
  yieldNow,
} from "../fiber.ts";
import { Failure } from "../outcome.ts";
import { type Owner, finalize } from "../owner.ts";
import {
  type Channel,
  Done,
  type Pull,
  RtSink,
  type SinkEnd,
  asBigInt,
  asChunk,
  asOption,
  asPair,
  asSinkEnd,
  channelOf,
  cleanExitValue,
  doneOf,
  firstTypedError,
  fromTransform,
  isStep,
  sinkEnd,
  sinkOf,
} from "./pull.ts";
import { channelMapDone, channelUnwrap } from "./channel_core.ts";

// ---------------------------------------------------------------------------
// Internal helpers
// ---------------------------------------------------------------------------

type FlickEnd = readonly [unknown, Option<ReadonlyArray<unknown>>];

export const toSinkEnd = (raw: unknown): SinkEnd => {
  const [val, optRaw] = asPair(raw);
  const opt = asOption(optRaw);
  return sinkEnd(val, opt._tag === "Some" ? asChunk(opt.value) : undefined);
};

const fromSinkEnd = (end: SinkEnd): FlickEnd => [
  end.value,
  end.leftover !== undefined && end.leftover.length > 0 ? some(end.leftover) : none,
];

function* drainChannelEnd(pull: Pull): Run {
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = pull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return asSinkEnd(item.value);
  }
}

export const sinkFromChannel = (self: Channel): RtSink =>
  new RtSink((upstream, scope) => drainChannelEnd(self.transform(upstream, scope)));

function* sinkToChannelStep(self: RtSink, upstream: Pull, scope: Owner): Run {
  const res = self.transform(upstream, scope);
  const end = asSinkEnd(isStep(res) ? yield res : res);
  return doneOf(end);
}

export const sinkToChannel = (self: RtSink): Channel =>
  fromTransform((upstream, scope) => () => sinkToChannelStep(self, upstream, scope));

function* mapEndStep(
  self: RtSink,
  upstream: Pull,
  scope: Owner,
  f: (end: SinkEnd) => unknown,
): Run {
  const res = self.transform(upstream, scope);
  const end = asSinkEnd(isStep(res) ? yield res : res);
  const mapped = f(end);
  return asSinkEnd(isStep(mapped) ? yield mapped : mapped);
}

export const sinkMapEnd = (self: RtSink, f: (end: SinkEnd) => unknown): RtSink =>
  new RtSink((upstream, scope) => mapEndStep(self, upstream, scope, f));

function* mapInputPullAsync(first: unknown, f: (chunk: ReadonlyArray<unknown>) => unknown): Run {
  const item = yield first;
  if (item instanceof Done) return item;
  const out = f(asChunk(item));
  return isStep(out) ? yield out : out;
}

const sinkMapInputArray = (self: RtSink, f: (chunk: ReadonlyArray<unknown>) => unknown): RtSink =>
  new RtSink((upstream, scope) =>
    self.transform(() => {
      const raw = upstream();
      if (isStep(raw)) return mapInputPullAsync(raw, f);
      if (raw instanceof Done) return raw;
      return f(asChunk(raw));
    }, scope),
  );

function* trackedUpstreamStep(upstream: Pull, state: { ended: boolean }): Run {
  const exit = asExit(yield exitOf(upstream));
  if (exit.cause !== undefined) {
    state.ended = true;
    return raise(exit.cause);
  }
  if (exit.value instanceof Done) state.ended = true;
  return exit.value;
}

const upstreamTracked = (upstream: Pull, state: { ended: boolean }): Pull => () =>
  trackedUpstreamStep(upstream, state);

function* flatMapSinkStep(
  self: RtSink,
  f: (a: unknown) => RtSink,
  upstream: Pull,
  scope: Owner,
): Run {
  const state = { ended: false };
  const firstRes = self.transform(upstreamTracked(upstream, state), scope);
  const first = asSinkEnd(isStep(firstRes) ? yield firstRes : firstRes);
  let leftover = first.leftover;
  const nextUpstream: Pull = () => {
    if (leftover !== undefined) {
      const arr = leftover;
      leftover = undefined;
      return arr;
    }
    if (state.ended) return doneOf(undefined);
    return upstream();
  };
  const secondRes = f(first.value).transform(nextUpstream, scope);
  const second = asSinkEnd(isStep(secondRes) ? yield secondRes : secondRes);
  if (leftover === undefined) return second;
  const combined =
    second.leftover !== undefined ? [...second.leftover, ...leftover] : leftover;
  return sinkEnd(second.value, combined);
}

function* orElseSinkStep(
  self: RtSink,
  f: (err: unknown) => RtSink,
  upstream: Pull,
  scope: Owner,
): Run {
  const state = { ended: false };
  const exit = asExit(yield exitOf(() => self.transform(upstreamTracked(upstream, state), scope)));
  if (exit.cause === undefined) return asSinkEnd(exit.value);
  const typed = firstTypedError(exit.cause);
  if (typed === undefined) return raise(exit.cause);
  const nextUpstream: Pull = () => (state.ended ? doneOf(undefined) : upstream());
  const secondRes = f(typed[0]).transform(nextUpstream, scope);
  return asSinkEnd(isStep(secondRes) ? yield secondRes : secondRes);
}

function* catchSinkStep(
  self: RtSink,
  pick: (cause: Cause) => readonly [unknown] | undefined,
  upstream: Pull,
  scope: Owner,
): Run {
  const exit = asExit(yield exitOf(() => self.transform(upstream, scope)));
  if (exit.cause === undefined) return asSinkEnd(exit.value);
  if (unwinds(exit.cause)) return raise(exit.cause);
  const handled = pick(exit.cause);
  if (handled === undefined) return raise(exit.cause);
  const v = isStep(handled[0]) ? yield handled[0] : handled[0];
  return sinkEnd(v);
}

function* mapErrorSinkStep(
  self: RtSink,
  f: (err: unknown) => unknown,
  upstream: Pull,
  scope: Owner,
): Run {
  const exit = asExit(yield exitOf(() => self.transform(upstream, scope)));
  if (exit.cause === undefined) return asSinkEnd(exit.value);
  const typed = firstTypedError(exit.cause);
  if (typed === undefined) return raise(exit.cause);
  return raise(fail(f(typed[0])));
}

function* onExitSinkStep(
  self: RtSink,
  f: (exit: Exit) => unknown,
  upstream: Pull,
  scope: Owner,
): Run {
  const exit = asExit(yield exitOf(() => self.transform(upstream, scope)));
  const cleaned = cleanExitValue(exit);
  const observed = cleaned.cause !== undefined ? cleaned : succeeded(asSinkEnd(cleaned.value).value);
  const finExit = asExit(yield exitOf(() => uninterruptible(() => f(observed))));
  const combined = finalize(cleaned, finExit);
  if (combined.cause !== undefined) return raise(combined.cause);
  return asSinkEnd(cleaned.value);
}

function* summarizedSinkStep(
  self: RtSink,
  summary: () => unknown,
  f: (start: unknown, end: unknown) => unknown,
  upstream: Pull,
  scope: Owner,
): Run {
  const startRaw = summary();
  const start = isStep(startRaw) ? yield startRaw : startRaw;
  const res = self.transform(upstream, scope);
  const end = asSinkEnd(isStep(res) ? yield res : res);
  const finishRaw = summary();
  const finish = isStep(finishRaw) ? yield finishRaw : finishRaw;
  return sinkEnd([end.value, f(start, finish)], end.leftover);
}

function* mapChunkEffectStep(
  chunk: ReadonlyArray<unknown>,
  f: (x: unknown) => unknown,
): Run {
  const out: Array<unknown> = [];
  for (let i = 0; i < chunk.length; i++) {
    const r = f(chunk[i]);
    out.push(isStep(r) ? yield r : r);
  }
  return out;
}

function* mapEffectEndResult(f: (end: FlickEnd) => unknown, end: SinkEnd): Run {
  const r = f(fromSinkEnd(end));
  return toSinkEnd(isStep(r) ? yield r : r);
}

function* mapEffectValueResult(f: (a: unknown) => unknown, end: SinkEnd): Run {
  const r = f(end.value);
  return sinkEnd(isStep(r) ? yield r : r, end.leftover);
}

function* unwrapSinkTask(task: () => unknown): Run {
  const s = sinkOf(yield task());
  return sinkToChannel(s);
}

// ---------------------------------------------------------------------------
// Exported combinator bindings
// ---------------------------------------------------------------------------

export const flickFromChannel = (channel: Channel): RtSink =>
  sinkFromChannel(channelMapDone(channelOf(channel), (d) => toSinkEnd(d)));

export const flickToChannel = (self: RtSink): Channel =>
  channelMapDone(sinkToChannel(sinkOf(self)), (d) => fromSinkEnd(asSinkEnd(d)));

export const ignoreLeftover = (self: RtSink): RtSink =>
  sinkMapEnd(sinkOf(self), (end) => sinkEnd(end.value));

export const map =
  (f: (a: unknown) => unknown) =>
  (self: RtSink): RtSink =>
    sinkMapEnd(sinkOf(self), (end) => sinkEnd(f(end.value), end.leftover));

const asSink =
  (b: unknown) =>
  (self: RtSink): RtSink =>
    sinkMapEnd(sinkOf(self), (end) => sinkEnd(b, end.leftover));
export { asSink as as };

export const mapInput =
  (f: (x: unknown) => unknown) =>
  (self: RtSink): RtSink =>
    sinkMapInputArray(sinkOf(self), (chunk) => {
      const out: Array<unknown> = [];
      for (let i = 0; i < chunk.length; i++) out.push(f(chunk[i]));
      return out;
    });

export const mapInputEffect =
  (f: (x: unknown) => unknown) =>
  (self: RtSink): RtSink =>
    sinkMapInputArray(sinkOf(self), (chunk) => mapChunkEffectStep(chunk, f));

export const mapInputArray =
  (f: (chunk: ReadonlyArray<unknown>) => ReadonlyArray<unknown>) =>
  (self: RtSink): RtSink =>
    sinkMapInputArray(sinkOf(self), f);

export const mapInputArrayEffect =
  (f: (chunk: ReadonlyArray<unknown>) => unknown) =>
  (self: RtSink): RtSink =>
    sinkMapInputArray(sinkOf(self), f);

export const flickMapEnd =
  (f: (end: FlickEnd) => FlickEnd) =>
  (self: RtSink): RtSink =>
    sinkMapEnd(sinkOf(self), (end) => toSinkEnd(f(fromSinkEnd(end))));

export const flickMapEffectEnd =
  (f: (end: FlickEnd) => unknown) =>
  (self: RtSink): RtSink =>
    sinkMapEnd(sinkOf(self), (end) => mapEffectEndResult(f, end));

export const mapEffect =
  (f: (a: unknown) => unknown) =>
  (self: RtSink): RtSink =>
    sinkMapEnd(sinkOf(self), (end) => mapEffectValueResult(f, end));

export const mapError =
  (f: (err: unknown) => unknown) =>
  (self: RtSink): RtSink =>
    new RtSink((upstream, scope) => mapErrorSinkStep(sinkOf(self), f, upstream, scope));

export const mapLeftover =
  (f: (l: unknown) => unknown) =>
  (self: RtSink): RtSink =>
    sinkMapEnd(sinkOf(self), (end) => {
      if (end.leftover === undefined) return end;
      const out: Array<unknown> = [];
      for (let i = 0; i < end.leftover.length; i++) out.push(f(end.leftover[i]));
      return sinkEnd(end.value, out);
    });

export const flatMap =
  (f: (a: unknown) => RtSink) =>
  (self: RtSink): RtSink =>
    new RtSink((upstream, scope) => flatMapSinkStep(sinkOf(self), f, upstream, scope));

export const unwrap = (task: () => unknown): RtSink =>
  sinkFromChannel(channelUnwrap(() => unwrapSinkTask(task)));

export const summarized =
  (summary: () => unknown, f: (start: unknown, end: unknown) => unknown) =>
  (self: RtSink): RtSink =>
    new RtSink((upstream, scope) => summarizedSinkStep(sinkOf(self), summary, f, upstream, scope));

export const withDuration = (self: RtSink): RtSink =>
  summarized(
    () => clock().monotonic(),
    (start, end) => fromNanos(asBigInt(end) - asBigInt(start)),
  )(self);

export const provideService =
  (tag: object, impl: unknown) =>
  (self: RtSink): RtSink =>
    new RtSink((upstream, scope) =>
      new Under(extend(currentCtx(), tag, impl), () => sinkOf(self).transform(upstream, scope)),
    );

export const orElse =
  (f: (err: unknown) => RtSink) =>
  (self: RtSink): RtSink =>
    new RtSink((upstream, scope) => orElseSinkStep(sinkOf(self), f, upstream, scope));

const catchSink =
  (f: (err: unknown) => unknown) =>
  (self: RtSink): RtSink =>
    new RtSink((upstream, scope) =>
      catchSinkStep(
        sinkOf(self),
        (c) => {
          const typed = firstTypedError(c);
          return typed === undefined ? undefined : [f(typed[0])];
        },
        upstream,
        scope,
      ),
    );
export { catchSink as catch };

export const flickCatchCause =
  (f: (failure: Failure) => unknown) =>
  (self: RtSink): RtSink =>
    new RtSink((upstream, scope) =>
      catchSinkStep(sinkOf(self), (c) => [f(new Failure(c))], upstream, scope),
    );

export const flickOnExit =
  (f: (exit: Exit) => unknown) =>
  (self: RtSink): RtSink =>
    new RtSink((upstream, scope) => onExitSinkStep(sinkOf(self), f, upstream, scope));

export const ensuring =
  (task: () => unknown) =>
  (self: RtSink): RtSink =>
    new RtSink((upstream, scope) => onExitSinkStep(sinkOf(self), () => task(), upstream, scope));
