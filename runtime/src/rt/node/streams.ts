// Backpressure-preserving bridges between Node.js / Web streams and Flick rt
// streams, kept in one module so future host packages can take them directly.
import type { Readable, Writable } from "node:stream";

import { Raise, fail, raise } from "../cause.ts";
import { type Run, Suspend, chunkShouldYield, yieldNow } from "../fiber.ts";
import { addTo } from "../owner.ts";
import { DONE_UNIT, Done, type Pull, RtStream, asChunk, fromTransform, isStep, runWith } from "../stream/pull_core.ts";

const encoder = /*#__PURE__*/ new TextEncoder();
const noop = (): void => undefined;

const chunkToByteList = (chunk: unknown): Array<number> => {
  if (chunk instanceof Uint8Array) return Array.from(chunk);
  if (typeof chunk === "string") return Array.from(encoder.encode(chunk));
  throw new TypeError("expected bytes or string from Readable");
};

const toBuffer = (item: unknown, mode: "bytes" | "text"): Uint8Array => {
  if (mode === "text") {
    if (typeof item === "string") return encoder.encode(item);
    throw new TypeError("expected string chunk in text stream");
  }
  if (item instanceof Uint8Array) return item;
  if (Array.isArray(item)) return Uint8Array.from(item);
  throw new TypeError("expected byte list chunk in byte stream");
};

interface ReadableState {
  readonly readable: Readable;
  readonly convert: (chunk: unknown) => unknown;
  readonly mapError: (err: unknown) => unknown;
  readonly cleanup: () => void;
  ended: boolean;
  closed: boolean;
  hasError: boolean;
  error: unknown;
  wake: (() => void) | undefined;
}

function* pullReadableStep(state: ReadableState): Run {
  for (;;) {
    if (state.hasError) {
      state.cleanup();
      return raise(fail(state.mapError(state.error)));
    }
    const chunk: unknown = state.readable.read();
    if (chunk !== null) {
      return [state.convert(chunk)];
    }
    if (state.ended || state.readable.readableEnded) {
      state.cleanup();
      return DONE_UNIT;
    }
    if (state.closed || state.readable.destroyed) {
      state.cleanup();
      if (state.hasError) return raise(fail(state.mapError(state.error)));
      return DONE_UNIT;
    }
    yield new Suspend((resolve) => {
      let settled = false;
      const done = (): void => {
        if (settled) return;
        settled = true;
        state.wake = undefined;
        state.readable.off("readable", done);
        resolve(undefined);
      };
      state.wake = done;
      state.readable.once("readable", done);
      if (state.hasError || state.ended || state.closed || state.readable.readableEnded || state.readable.destroyed) {
        done();
      }
      return () => {
        if (settled) return;
        settled = true;
        if (state.wake === done) state.wake = undefined;
        state.readable.off("readable", done);
      };
    });
  }
}

/**
 * Turns a paused-mode Node `Readable` into an rt stream: pulls call `read()`
 * only on demand (never attaching a `data` listener) and closing the run's
 * scope destroys the `Readable` exactly once.
 */
export const fromNodeReadable = (
  open: () => Readable,
  mapError: (err: unknown) => unknown,
  convert: (chunk: unknown) => unknown = chunkToByteList,
  destroyOnClose = true,
): RtStream =>
  new RtStream(
    fromTransform((_upstream, scope) => {
      let readable: Readable;
      try {
        readable = open();
      } catch (err) {
        return () => raise(fail(mapError(err)));
      }
      let cleaned = false;
      const onError = (err: unknown): void => {
        if (!state.hasError) {
          state.hasError = true;
          state.error = err;
        }
        state.wake?.();
      };
      const onEnd = (): void => {
        state.ended = true;
        state.wake?.();
      };
      const onClose = (): void => {
        state.closed = true;
        state.wake?.();
      };
      const cleanup = (): void => {
        if (cleaned) return;
        cleaned = true;
        state.wake = undefined;
        readable.off("error", onError);
        readable.off("end", onEnd);
        readable.off("close", onClose);
        if (destroyOnClose) {
          if (!readable.destroyed) {
            readable.on("error", noop);
            readable.destroy();
          }
        } else if (!readable.destroyed) {
          readable.pause();
        }
      };
      const state: ReadableState = {
        readable,
        convert,
        mapError,
        cleanup,
        ended: readable.readableEnded,
        closed: readable.destroyed,
        hasError: false,
        error: undefined,
        wake: undefined,
      };
      readable.on("error", onError);
      readable.once("end", onEnd);
      readable.once("close", onClose);
      addTo(scope, cleanup, true);
      return () => pullReadableStep(state);
    }),
  );

interface WebReaderState<A> {
  readonly reader: ReadableStreamDefaultReader<A>;
  readonly convert: (chunk: A) => unknown;
  readonly mapError: (err: unknown) => unknown;
  readonly finish: () => void;
  done: boolean;
}

function* pullWebReaderStep<A>(state: WebReaderState<A>): Run {
  for (;;) {
    if (state.done) return DONE_UNIT;
    let res: ReadableStreamReadResult<A>;
    try {
      // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- Promise resolves to ReadableStreamReadResult<A>
      res = (yield new Suspend((resolve, reject) => {
        let active = true;
        void state.reader.read().then(
          (r) => {
            if (active) resolve(r);
          },
          (err) => {
            if (active) reject(err);
          },
        );
        return () => {
          active = false;
        };
      })) as ReadableStreamReadResult<A>;
    } catch (err) {
      if (err instanceof Raise) throw err;
      state.done = true;
      state.finish();
      return raise(fail(state.mapError(err)));
    }
    if (res.done) {
      state.done = true;
      state.finish();
      return DONE_UNIT;
    }
    const chunk = res.value;
    if (chunk instanceof Uint8Array && chunk.length === 0) continue;
    return [state.convert(chunk)];
  }
}

/**
 * Turns a Web `ReadableStream` into an rt stream: calls `reader.read()` only
 * when pulled and cancels the reader exactly once when the run's scope closes.
 */
export const fromWebReadableStream = <A>(
  open: () => ReadableStream<A>,
  convert: (chunk: A) => unknown,
  mapError: (err: unknown) => unknown,
): RtStream =>
  new RtStream(
    fromTransform((_upstream, scope) => {
      let stream: ReadableStream<A>;
      let reader: ReadableStreamDefaultReader<A>;
      try {
        stream = open();
        reader = stream.getReader();
      } catch (err) {
        return () => raise(fail(mapError(err)));
      }
      let settled = false;
      const finish = (): void => {
        if (settled) return;
        settled = true;
        try {
          reader.releaseLock();
        } catch {
          // already released or errored
        }
      };
      const cancel = (): void => {
        if (settled) return;
        settled = true;
        void reader.cancel().catch(noop);
      };
      const state: WebReaderState<A> = {
        reader,
        convert,
        mapError,
        finish,
        done: false,
      };
      addTo(scope, cancel, true);
      return () => pullWebReaderStep(state);
    }),
  );

export interface WriteStreamOptions {
  readonly mode: "bytes" | "text";
  readonly contentLength?: number | undefined;
  readonly onBeforeFirstWrite?: (() => void) | undefined;
}

interface WritableTracker {
  readonly writable: Writable;
  finished: boolean;
  closed: boolean;
  hasError: boolean;
  error: unknown;
  wake: (() => void) | undefined;
}

const waitDrain = (t: WritableTracker): Suspend =>
  new Suspend((resolve) => {
    let settled = false;
    const done = (): void => {
      if (settled) return;
      settled = true;
      t.wake = undefined;
      t.writable.off("drain", done);
      resolve(undefined);
    };
    t.wake = done;
    t.writable.once("drain", done);
    if (t.hasError || t.closed || t.finished || t.writable.destroyed) done();
    return () => {
      if (settled) return;
      settled = true;
      if (t.wake === done) t.wake = undefined;
      t.writable.off("drain", done);
    };
  });

const waitFinish = (t: WritableTracker): Suspend =>
  new Suspend((resolve) => {
    let settled = false;
    const done = (): void => {
      if (settled) return;
      settled = true;
      t.wake = undefined;
      resolve(undefined);
    };
    t.wake = done;
    if (t.hasError || t.finished || t.closed || t.writable.writableFinished || t.writable.destroyed) {
      done();
    }
    return () => {
      if (settled) return;
      settled = true;
      if (t.wake === done) t.wake = undefined;
    };
  });

function* writePullToWritable(pull: Pull, writable: Writable, options: WriteStreamOptions): Run {
  const tracker: WritableTracker = {
    writable,
    finished: writable.writableFinished,
    closed: writable.destroyed,
    hasError: false,
    error: undefined,
    wake: undefined,
  };
  const onError = (err: unknown): void => {
    if (!tracker.hasError) {
      tracker.hasError = true;
      tracker.error = err;
    }
    tracker.wake?.();
  };
  const onFinish = (): void => {
    tracker.finished = true;
    tracker.wake?.();
  };
  const onClose = (): void => {
    tracker.closed = true;
    tracker.wake?.();
  };
  writable.on("error", onError);
  writable.once("finish", onFinish);
  writable.once("close", onClose);

  let remaining = options.contentLength;
  let started = false;
  const ensureStarted = (): void => {
    if (started) return;
    started = true;
    options.onBeforeFirstWrite?.();
  };
  try {
    for (;;) {
      if (tracker.hasError) throw tracker.error instanceof Error ? tracker.error : new Error(String(tracker.error));
      if (tracker.closed || writable.destroyed) throw new Error("Writable stream closed prematurely");
      if (chunkShouldYield()) yield yieldNow();
      const raw = pull();
      const item = isStep(raw) ? yield raw : raw;
      if (item instanceof Done) break;
      const chunk = asChunk(item);
      for (let i = 0; i < chunk.length; i++) {
        if (tracker.hasError) throw tracker.error instanceof Error ? tracker.error : new Error(String(tracker.error));
        if (tracker.closed || writable.destroyed) throw new Error("Writable stream closed prematurely");
        const buf = toBuffer(chunk[i], options.mode);
        if (remaining !== undefined) {
          remaining -= buf.length;
          if (remaining < 0) {
            throw new Error(`Response body doesn't match content-length of ${options.contentLength}`);
          }
        }
        if (buf.length === 0) continue;
        ensureStarted();
        const ok = writable.write(buf);
        if (!ok) {
          yield waitDrain(tracker);
          if (tracker.hasError) throw tracker.error instanceof Error ? tracker.error : new Error(String(tracker.error));
          if (tracker.closed && !tracker.finished) throw new Error("Writable stream closed prematurely");
        }
      }
    }
    if (remaining !== undefined && remaining > 0) {
      throw new Error(`Response body doesn't match content-length of ${options.contentLength}`);
    }
    ensureStarted();
    if (!writable.writableEnded && !writable.destroyed) {
      writable.end();
      yield waitFinish(tracker);
    }
    if (tracker.hasError) throw tracker.error instanceof Error ? tracker.error : new Error(String(tracker.error));
    if (tracker.closed && !tracker.finished && !writable.writableFinished) {
      throw new Error("Writable stream closed before finish");
    }
    return undefined;
  } finally {
    tracker.wake = undefined;
    writable.off("error", onError);
    writable.off("finish", onFinish);
    writable.off("close", onClose);
  }
}

/**
 * Pulls `stream` into Node `writable`, waiting for `drain` whenever `write()`
 * returns `false` and ending with `end()`. Interruption closes the stream's
 * scope and runs its finalizers once.
 */
export const writeStreamToNodeWritable = (
  stream: RtStream,
  writable: Writable,
  options: WriteStreamOptions,
): Run => runWith(stream.ch, (pull) => writePullToWritable(pull, writable, options));
