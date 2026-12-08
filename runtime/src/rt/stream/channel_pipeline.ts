// Channel filtering, stateful scanning/accumulating, text/lines, and piping.
import { type Result } from "../../core/data.ts";
import { type Cause, die, isDie, raise } from "../cause.ts";
import { type Run, asExit, chunkShouldYield, exitOf, yieldNow } from "../fiber.ts";
import {
  type Channel,
  Done,
  type Pull,
  asChunk,
  asNumber,
  asPair,
  asResult,
  doneOf,
  fromTransform,
  isStep,
  transformPull,
} from "./pull.ts";

// ---------------------------------------------------------------------------
// Shared async map helper (also used by channel_core.ts)
// ---------------------------------------------------------------------------

export function* mapStepAsync(step: unknown, f: (o: unknown) => unknown): Run {
  const item = yield step;
  if (item instanceof Done) return item;
  const out = f(item);
  return isStep(out) ? yield out : out;
}

// ---------------------------------------------------------------------------
// Filtering and stateful transforms
// ---------------------------------------------------------------------------

const NO_MATCH: unique symbol = Symbol("NO_MATCH");

function* filterMapLoop(pull: Pull, f: (o: unknown) => unknown): Run {
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = pull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return item;
    const res = f(item);
    const out = isStep(res) ? yield res : res;
    if (out !== NO_MATCH) return out;
  }
}

function* filterArrayLoop(
  pull: Pull,
  pred: (o: unknown) => unknown,
  isResult: boolean,
): Run {
  for (;;) {
    if (chunkShouldYield()) yield yieldNow();
    const raw = pull();
    const item = isStep(raw) ? yield raw : raw;
    if (item instanceof Done) return item;
    const chunk = asChunk(item);
    const passes: Array<unknown> = [];
    for (let i = 0; i < chunk.length; i++) {
      const x = chunk[i];
      const r = pred(x);
      const v = isStep(r) ? yield r : r;
      if (isResult) {
        const res = asResult(v);
        if (res._tag === "Success") passes.push(res.success);
      } else if (v === true) {
        passes.push(x);
      }
    }
    if (passes.length > 0) return passes;
  }
}

function* mapAccumLoop(
  pull: Pull,
  f: (s: unknown, o: unknown) => unknown,
  st: { state: unknown; current: ReadonlyArray<unknown>; idx: number; cause: Cause | undefined },
): Run {
  while (st.idx >= st.current.length) {
    if (st.cause !== undefined) return raise(st.cause);
    const exit = asExit(yield exitOf(pull));
    if (exit.cause !== undefined) {
      st.cause = exit.cause;
      return raise(exit.cause);
    }
    if (exit.value instanceof Done) return exit.value;
    const res = f(st.state, exit.value);
    const pair = asPair(isStep(res) ? yield res : res);
    st.state = pair[0];
    st.current = asChunk(pair[1]);
    st.idx = 0;
  }
  return st.current[st.idx++];
}

function* scanStepAsync(
  st: { state: unknown },
  f: (s: unknown, o: unknown) => unknown,
  raw: unknown,
): Run {
  const item = isStep(raw) ? yield raw : raw;
  if (item instanceof Done) return item;
  const next = f(st.state, item);
  st.state = isStep(next) ? yield next : next;
  return st.state;
}

export const channelFilterMap = (self: Channel, f: (o: unknown) => unknown): Channel =>
  transformPull(self, (pull) => () => {
    for (;;) {
      const raw = pull();
      if (isStep(raw)) return filterMapStepAsync(pull, raw, f);
      if (raw instanceof Done) return raw;
      const res = f(raw);
      if (isStep(res)) return filterMapResAsync(pull, res, f);
      if (res !== NO_MATCH) return res;
    }
  });

function* filterMapStepAsync(pull: Pull, first: unknown, f: (o: unknown) => unknown): Run {
  const item = yield first;
  if (item instanceof Done) return item;
  const res = f(item);
  const out = isStep(res) ? yield res : res;
  if (out !== NO_MATCH) return out;
  return yield filterMapLoop(pull, f);
}

function* filterMapResAsync(pull: Pull, firstRes: unknown, f: (o: unknown) => unknown): Run {
  const out = yield firstRes;
  if (out !== NO_MATCH) return out;
  return yield filterMapLoop(pull, f);
}

const wrapPredicate = (p: (o: unknown) => unknown) => (o: unknown): unknown => {
  const r = p(o);
  return isStep(r) ? predicateResAsync(o, r) : r === true ? o : NO_MATCH;
};

function* predicateResAsync(o: unknown, step: unknown): Run {
  return (yield step) === true ? o : NO_MATCH;
}

const wrapFilter = (f: (o: unknown) => unknown) => (o: unknown): unknown => {
  const r = f(o);
  if (isStep(r)) return filterResAsync(r);
  const res = asResult(r);
  return res._tag === "Success" ? res.success : NO_MATCH;
};

function* filterResAsync(step: unknown): Run {
  const res = asResult(yield step);
  return res._tag === "Success" ? res.success : NO_MATCH;
}

export const filter =
  (p: (o: unknown) => boolean) =>
  (self: Channel): Channel =>
    channelFilterMap(self, wrapPredicate(p));

export const filterEffect =
  (p: (o: unknown) => unknown) =>
  (self: Channel): Channel =>
    channelFilterMap(self, wrapPredicate(p));

export const filterMap =
  (f: (o: unknown) => Result<unknown, unknown>) =>
  (self: Channel): Channel =>
    channelFilterMap(self, wrapFilter(f));

export const filterMapEffect =
  (f: (o: unknown) => unknown) =>
  (self: Channel): Channel =>
    channelFilterMap(self, wrapFilter(f));

export const channelFilterArray = (
  self: Channel,
  pred: (o: unknown) => unknown,
  isResult: boolean,
): Channel =>
  transformPull(self, (pull) => () => {
    for (;;) {
      const raw = pull();
      if (isStep(raw)) return filterArrayStepAsync(pull, raw, pred, isResult);
      if (raw instanceof Done) return raw;
      const chunk = asChunk(raw);
      const passes: Array<unknown> = [];
      for (let i = 0; i < chunk.length; i++) {
        const x = chunk[i];
        const r = pred(x);
        if (isStep(r)) return filterArrayMidAsync(pull, chunk, i, r, passes, pred, isResult);
        if (isResult) {
          const res = asResult(r);
          if (res._tag === "Success") passes.push(res.success);
        } else if (r === true) {
          passes.push(x);
        }
      }
      if (passes.length > 0) return passes;
    }
  });

function* filterArrayStepAsync(
  pull: Pull,
  first: unknown,
  pred: (o: unknown) => unknown,
  isResult: boolean,
): Run {
  const item = yield first;
  if (item instanceof Done) return item;
  const chunk = asChunk(item);
  const passes: Array<unknown> = [];
  for (let i = 0; i < chunk.length; i++) {
    const x = chunk[i];
    const r = pred(x);
    const v = isStep(r) ? yield r : r;
    if (isResult) {
      const res = asResult(v);
      if (res._tag === "Success") passes.push(res.success);
    } else if (v === true) {
      passes.push(x);
    }
  }
  if (passes.length > 0) return passes;
  return yield filterArrayLoop(pull, pred, isResult);
}

function* filterArrayMidAsync(
  pull: Pull,
  chunk: ReadonlyArray<unknown>,
  idx: number,
  firstRes: unknown,
  passes: Array<unknown>,
  pred: (o: unknown) => unknown,
  isResult: boolean,
): Run {
  const firstVal = yield firstRes;
  if (isResult) {
    const res = asResult(firstVal);
    if (res._tag === "Success") passes.push(res.success);
  } else if (firstVal === true) {
    passes.push(chunk[idx]);
  }
  for (let i = idx + 1; i < chunk.length; i++) {
    const x = chunk[i];
    const r = pred(x);
    const v = isStep(r) ? yield r : r;
    if (isResult) {
      const res = asResult(v);
      if (res._tag === "Success") passes.push(res.success);
    } else if (v === true) {
      passes.push(x);
    }
  }
  if (passes.length > 0) return passes;
  return yield filterArrayLoop(pull, pred, isResult);
}

export const filterArray =
  (p: (o: unknown) => boolean) =>
  (self: Channel): Channel =>
    channelFilterArray(self, p, false);

export const filterArrayEffect =
  (p: (o: unknown) => unknown) =>
  (self: Channel): Channel =>
    channelFilterArray(self, p, false);

export const filterMapArray =
  (f: (o: unknown) => Result<unknown, unknown>) =>
  (self: Channel): Channel =>
    channelFilterArray(self, f, true);

export const filterMapArrayEffect =
  (f: (o: unknown) => unknown) =>
  (self: Channel): Channel =>
    channelFilterArray(self, f, true);

export const mapAccum =
  (initial: (unit: undefined) => unknown, f: (s: unknown, o: unknown) => unknown) =>
  (self: Channel): Channel =>
    transformPull(self, (pull) => {
      const st = {
        state: initial(undefined),
        current: [] as ReadonlyArray<unknown>,
        idx: 0,
        cause: undefined as Cause | undefined,
      };
      return () => mapAccumLoop(pull, f, st);
    });

export const scan =
  (initial: unknown, f: (s: unknown, o: unknown) => unknown) =>
  (self: Channel): Channel =>
    transformPull(self, (pull) => {
      const st = { state: initial, first: true };
      return () => {
        if (st.first) {
          st.first = false;
          return st.state;
        }
        const raw = pull();
        if (isStep(raw)) return scanStepAsync(st, f, raw);
        if (raw instanceof Done) return raw;
        const next = f(st.state, raw);
        if (isStep(next)) return scanValAsync(st, next);
        st.state = next;
        return st.state;
      };
    });

function* scanValAsync(st: { state: unknown }, step: unknown): Run {
  st.state = yield step;
  return st.state;
}

export const scanEffect = scan;

// ---------------------------------------------------------------------------
// Text, lines, and piping
// ---------------------------------------------------------------------------

/** Marker carrying an upstream failure across `pipeToOrFail` as a defect. */
class PipedFailure {
  declare readonly cause: Cause;
  constructor(cause: Cause) {
    this.cause = cause;
  }
}

function* pipeOrFailUpStep(up: Pull): Run {
  const exit = asExit(yield exitOf(up));
  if (exit.cause === undefined) return exit.value;
  return raise(die(new PipedFailure(exit.cause)));
}

function* pipeOrFailOutStep(pull: Pull): Run {
  const exit = asExit(yield exitOf(pull));
  if (exit.cause === undefined) return exit.value;
  const piped = exit.cause.reasons.find((r) => isDie(r) && r.defect instanceof PipedFailure);
  if (piped !== undefined && isDie(piped) && piped.defect instanceof PipedFailure) {
    return raise(piped.defect.cause);
  }
  return raise(exit.cause);
}

interface SplitLinesState {
  builder: string;
  midCRLF: boolean;
  ended: boolean;
  leftover: unknown;
}

const splitChunkLines = (chunk: ReadonlyArray<unknown>, st: SplitLinesState): Array<string> => {
  const lines: Array<string> = [];
  for (let i = 0; i < chunk.length; i++) {
    const str = String(chunk[i]);
    if (str.length === 0) continue;
    let from = 0;
    let cr = str.indexOf("\r", 0);
    let lf = str.indexOf("\n", 0);
    if (st.midCRLF) {
      if (lf === 0) {
        from = 1;
        lf = str.indexOf("\n", from);
      }
      st.midCRLF = false;
    }
    while (cr !== -1 || lf !== -1) {
      if (cr === -1 || (lf !== -1 && lf < cr)) {
        lines.push(st.builder + str.slice(from, lf));
        st.builder = "";
        from = lf + 1;
        lf = str.indexOf("\n", from);
        continue;
      }
      lines.push(st.builder + str.slice(from, cr));
      st.builder = "";
      if (str.length === cr + 1) {
        st.midCRLF = true;
        from = str.length;
        cr = -1;
        continue;
      }
      from = lf === cr + 1 ? cr + 2 : cr + 1;
      cr = str.indexOf("\r", from);
      lf = str.indexOf("\n", from);
    }
    st.builder += str.slice(from);
  }
  return lines;
};

function* splitLinesAsync(upstream: Pull, st: SplitLinesState, first: unknown): Run {
  let item = yield first;
  for (;;) {
    if (item instanceof Done) {
      st.ended = true;
      st.leftover = item.value;
      if (st.builder.length > 0) {
        const last = st.builder;
        st.builder = "";
        st.midCRLF = false;
        return [last];
      }
      return item;
    }
    const lines = splitChunkLines(asChunk(item), st);
    if (lines.length > 0) return lines;
    const raw = upstream();
    item = isStep(raw) ? yield raw : raw;
  }
}

export const channelSplitLines = (): Channel =>
  fromTransform((upstream) => {
    const st: SplitLinesState = { builder: "", midCRLF: false, ended: false, leftover: undefined };
    return () => {
      for (;;) {
        if (st.ended) return doneOf(st.leftover);
        const raw = upstream();
        if (isStep(raw)) return splitLinesAsync(upstream, st, raw);
        if (raw instanceof Done) {
          st.ended = true;
          st.leftover = raw.value;
          if (st.builder.length > 0) {
            const last = st.builder;
            st.builder = "";
            st.midCRLF = false;
            return [last];
          }
          return raw;
        }
        const lines = splitChunkLines(asChunk(raw), st);
        if (lines.length > 0) return lines;
      }
    };
  });

export const splitLines = (): Channel => channelSplitLines();

const decodeChunkBytes = (decoder: TextDecoder, chunk: ReadonlyArray<unknown>): Array<string> => {
  const out: Array<string> = [];
  for (let i = 0; i < chunk.length; i++) {
    const bytes = asChunk(chunk[i]);
    const buf = new Uint8Array(bytes.length);
    for (let j = 0; j < bytes.length; j++) buf[j] = asNumber(bytes[j]);
    out.push(decoder.decode(buf, { stream: true }));
  }
  return out;
};

export const channelDecodeText = (encoding: string): Channel =>
  fromTransform((upstream) => {
    const decoder = new TextDecoder(encoding);
    return () => {
      const raw = upstream();
      if (isStep(raw)) return mapStepAsync(raw, (chunk) => decodeChunkBytes(decoder, asChunk(chunk)));
      if (raw instanceof Done) return raw;
      return decodeChunkBytes(decoder, asChunk(raw));
    };
  });

export const flickDecodeText = (encoding: string): Channel => channelDecodeText(encoding);

const TEXT_ENCODER = /*#__PURE__*/ new TextEncoder();

const encodeChunkText = (chunk: ReadonlyArray<unknown>): Array<Array<number>> => {
  const out: Array<Array<number>> = [];
  for (let i = 0; i < chunk.length; i++) {
    out.push(Array.from(TEXT_ENCODER.encode(String(chunk[i]))));
  }
  return out;
};

export const channelEncodeText: Channel = /*#__PURE__*/ fromTransform((upstream) => () => {
  const raw = upstream();
  if (isStep(raw)) return mapStepAsync(raw, (chunk) => encodeChunkText(asChunk(chunk)));
  if (raw instanceof Done) return raw;
  return encodeChunkText(asChunk(raw));
});

export const flickEncodeText = (): Channel => channelEncodeText;

export const channelPipeTo = (self: Channel, that: Channel): Channel =>
  fromTransform((upstream, scope) => that.transform(self.transform(upstream, scope), scope));

export const pipeTo =
  (that: Channel) =>
  (self: Channel): Channel =>
    channelPipeTo(self, that);

export const channelPipeToOrFail = (self: Channel, that: Channel): Channel =>
  fromTransform((upstream, scope) => {
    const up = self.transform(upstream, scope);
    const wrappedUp: Pull = () => pipeOrFailUpStep(up);
    const pull = that.transform(wrappedUp, scope);
    return () => pipeOrFailOutStep(pull);
  });

export const pipeToOrFail =
  (that: Channel) =>
  (self: Channel): Channel =>
    channelPipeToOrFail(self, that);
