// Why a computation failed: a flat list of reasons, joined by `combine` (each
// reason once) or `concat` (repeats kept). A failing computation throws a
// `Raise` holding its cause; a typed failure and the abort of a handler are the
// same thing thrown, the second a `Fail` whose error is a `Signal`.

/** Full structural equality hook installed once `rt/effects` or `rt/effect/Cause` loads. */
export const causeHooks: { equals?: (a: unknown, b: unknown) => boolean } = {};

const sameValue = (a: unknown, b: unknown): boolean => {
  // oxlint-disable-next-line no-self-compare -- SameValueZero: NaN equals NaN
  if (a === b || (a !== a && b !== b)) return true;
  if (typeof a !== "object" || a === null || typeof b !== "object" || b === null) return false;
  if (causeHooks.equals !== undefined) return causeHooks.equals(a, b);
  if (Array.isArray(a)) return Array.isArray(b) && a.length === b.length && a.every((v, i) => sameValue(v, b[i]));
  if (Array.isArray(b)) return false;
  const k = Object.keys(a);
  return k.length === Object.keys(b).length && k.every((p) => Object.hasOwn(b, p) && sameValue(Reflect.get(a, p), Reflect.get(b, p)));
};

export interface Fail {
  readonly _tag: "Fail";
  readonly error: unknown;
}
export interface Die {
  readonly _tag: "Die";
  readonly defect: unknown;
}
export interface Interrupt {
  readonly _tag: "Interrupt";
  readonly fiberId: number | undefined;
}
export type Reason = Fail | Die | Interrupt;

export interface Cause {
  readonly reasons: ReadonlyArray<Reason>;
}

export const empty: Cause = /*#__PURE__*/ Object.freeze({ reasons: Object.freeze([]) });

export const fromReasons = (reasons: ReadonlyArray<Reason>): Cause => ({ reasons });
export const failReason = (error: unknown): Fail => ({ _tag: "Fail", error });
export const dieReason = (defect: unknown): Die => ({ _tag: "Die", defect });
export const interruptReason = (fiberId: number | undefined): Interrupt => ({ _tag: "Interrupt", fiberId });

export const fail = (error: unknown): Cause => fromReasons([failReason(error)]);
export const die = (defect: unknown): Cause => fromReasons([dieReason(defect)]);
export const interrupt = (fiberId: number | undefined): Cause => fromReasons([interruptReason(fiberId)]);

/** Reasons are one when a typed error or a defect's value is equal; a thrown `Error` only equals itself. */
export const sameReason = (a: Reason, b: Reason): boolean => {
  if (isFail(a)) return isFail(b) && sameValue(a.error, b.error);
  if (isInterrupt(a)) return isInterrupt(b) && a.fiberId === b.fiberId;
  return isDie(b) && (a.defect instanceof Error || b.defect instanceof Error ? a.defect === b.defect : sameValue(a.defect, b.defect));
};

/** `c ⊕ c'`: both, each reason once; an empty one gives the other as it is. */
export const combine = (a: Cause, b: Cause): Cause => {
  if (a.reasons.length === 0) return b;
  if (b.reasons.length === 0) return a;
  const out: Array<Reason> = [];
  for (const r of [...a.reasons, ...b.reasons]) {
    if (!out.some((k) => sameReason(k, r))) out.push(r);
  }
  return fromReasons(out);
};

/** `c ⧺ c'`: both, repeats kept. */
export const concat = (a: Cause, b: Cause): Cause => {
  if (a.reasons.length === 0) return b;
  if (b.reasons.length === 0) return a;
  return fromReasons([...a.reasons, ...b.reasons]);
};

export const isFail = (r: Reason): r is Fail => r._tag === "Fail";
export const isDie = (r: Reason): r is Die => r._tag === "Die";
export const isInterrupt = (r: Reason): r is Interrupt => r._tag === "Interrupt";

export const hasFails = (c: Cause): boolean => c.reasons.some(isFail);
export const hasDies = (c: Cause): boolean => c.reasons.some(isDie);
export const hasInterrupts = (c: Cause): boolean => c.reasons.some(isInterrupt);
export const hasInterruptsOnly = (c: Cause): boolean => c.reasons.length > 0 && c.reasons.every(isInterrupt);

/** `dies c`: every typed failure a defect of the same value; handler signals are dropped. */
export const dies = (c: Cause): Cause =>
  fromReasons(c.reasons.filter((r) => !isSignalReason(r)).map((r) => (isFail(r) ? dieReason(r.error) : r)));

/** `elect c`: `dies c` when `c` has a real defect (turning typed failures to defects and dropping signals), `c` otherwise. */
export const elect = (c: Cause): Cause => (hasRealDie(c) ? dies(c) : c);

/** What a failing computation throws. Not an `Error`: it captures no stack. */
export class Raise {
  declare readonly cause: Cause;
  constructor(cause: Cause) {
    this.cause = cause;
  }
}

/** Fails with `cause`. */
export const raise = (cause: Cause): never => {
  // oxlint-disable-next-line typescript/only-throw-error -- the one thing a failure throws: no stack to capture
  throw new Raise(cause);
};

/** The cause of what a computation threw; anything but a `Raise` is a defect. */
export const causeOf = (thrown: unknown): Cause => (thrown instanceof Raise ? thrown.cause : die(thrown));

/**
 * Where a handler of effects unwinds to, as the error of a `Fail`: the `abort`
 * arm to run there, the failure of a `tail` arm, which is the handler's and not
 * its body's, or the discontinuing of its body. No `try` and no `Exit` takes it
 * for an error.
 */
const signals = /*#__PURE__*/ new WeakSet<object>();

export class Signal {
  declare readonly token: object;
  declare readonly arm: (() => unknown) | undefined;
  declare readonly cause: Cause | undefined;
  declare readonly discontinue: boolean;
  constructor(token: object, arm: (() => unknown) | undefined, cause: Cause | undefined, discontinue: boolean) {
    this.token = token;
    this.arm = arm;
    this.cause = cause;
    this.discontinue = discontinue;
    signals.add(this);
  }
}

/** Registers a handler unwinding signal (native or Effect-TS) without touching Proxy traps. */
export const markSignal = (signal: object): void => {
  signals.add(signal);
};

/** Whether `value` is a handler unwinding signal (native or bridged Effect-TS), without touching Proxy traps. */
export const isSignal = (value: unknown): boolean =>
  typeof value === "object" && value !== null && signals.has(value);

const isSignalReason = (r: Reason): boolean =>
  isSignal(isFail(r) ? r.error : isDie(r) ? r.defect : 0);

/** Whether `c` carries a defect other than a handler unwinding signal. */
export const hasRealDie = (c: Cause): boolean => c.reasons.some((r) => isDie(r) && !isSignal(r.defect));

/** Whether `c` unwinds to a handler of effects. */
export const unwinds = (c: Cause): boolean => c.reasons.some((r) => isFail(r) && isSignal(r.error));

/** Whether `c` carries any handler signal reason (`Fail` or `Die`). */
export const hasSignal = (c: Cause): boolean => c.reasons.some(isSignalReason);

/** `c` with handler unwinding signals removed, used when a real defect supersedes unwinding. */
export const stripSignals = (c: Cause): Cause => {
  const kept = c.reasons.filter((r) => !isSignalReason(r));
  return kept.length === c.reasons.length ? c : fromReasons(kept);
};

/** The signal of the handler `token` in `c`. */
export const signalOf = (c: Cause, token: object): Signal | undefined => {
  for (const r of c.reasons) {
    if (isFail(r) && r.error instanceof Signal && r.error.token === token) return r.error;
  }
  return undefined;
};

/** An exit observed by user code: real defects strip handler signals, pure unwinding re-raises. */
export const cleanExit = (exit: Exit): Exit => {
  const c = exit.cause;
  if (c === undefined) return exit;
  if (hasRealDie(c)) {
    const s = stripSignals(c);
    return s === c ? exit : failed(s);
  }
  return unwinds(c) ? raise(c) : exit;
};

/** The first typed failure of a cause without real defects, which recovery selects. */
export const recoverable = (c: Cause): Fail | undefined =>
  hasRealDie(c) || unwinds(c) ? undefined : c.reasons.find(isFail);

/** How a computation ended: `cause` is undefined on success. */
export class Exit {
  declare readonly value: unknown;
  declare readonly cause: Cause | undefined;
  constructor(value: unknown, cause: Cause | undefined) {
    this.value = value;
    this.cause = cause;
  }
}

export const succeeded = (value: unknown): Exit => new Exit(value, undefined);
export const failed = (cause: Cause): Exit => new Exit(undefined, cause);

/** What a runtime step gave, known to be an exit. */
export const asExit = (value: unknown): Exit => {
  if (value instanceof Exit) return value;
  throw new TypeError("not an exit");
};

/** The value of `exit`, or its failure thrown. */
export const raiseOf = (exit: Exit): unknown => {
  if (exit.cause !== undefined) return raise(exit.cause);
  return exit.value;
};

/** `cause` with `stop` added when `stop` is not already among its reasons. */
export const withInterruption = (cause: Cause, stop: Cause): Cause =>
  stop.reasons.every((r) => cause.reasons.some((k) => sameReason(k, r))) ? cause : concat(cause, stop);

/** `Failure e`: how a computation failed. */
export class Failure {
  declare readonly cause: Cause;
  /** Whether it is the interruption of a closing owner. */
  declare readonly shutdown: boolean;
  constructor(cause: Cause, shutdown = false) {
    this.cause = cause;
    this.shutdown = shutdown;
    Object.freeze(this);
  }
}

// Host process, buffered stdout, runtime trace and stress PRNG (inlined here so
// the rt startup graph avoids a separate host module; re-exported by `./host.ts`).
type SignalName = "SIGINT" | "SIGTERM";

interface Stream {
  write(chunk: string | Uint8Array, ...rest: Array<unknown>): unknown;
}

interface Process {
  readonly stdout: Stream;
  readonly stderr: Stream;
  readonly env: Readonly<Record<string, string | undefined>>;
  exitCode?: number | string | null | undefined;
  on(event: SignalName | "exit", handler: () => void): unknown;
  off(signal: SignalName, handler: () => void): unknown;
  readonly getBuiltinModule?: NodeJS.Process["getBuiltinModule"];
}

const host = (): Process | undefined => (globalThis as { process?: Process }).process;

// On Node stdout is buffered, as on the Go runtime: one `write` per 64 KiB, not per line.
const STDOUT_LIMIT = 64 * 1024;
let pending = "";
let eachLine = false;
let hooked = false;

/** From now on a line is written out as soon as it is printed: a fiber runs beside `main`, as Go's `concurrent`. */
export const flushEachLine = (): void => {
  eachLine = true;
};

/** Writes out what stdout holds, in one `write`. */
export const flushStdout = (): void => {
  if (pending === "") return;
  const text = pending;
  pending = "";
  host()?.stdout.write(text);
};

/** At exit the event loop is gone, so what stdout still holds is written synchronously. */
const flushAtExit = (): void => {
  if (pending === "") return;
  nodeFs().writeSync(1, pending);
  pending = "";
};

/** Makes a write to `stream` that bypasses `writeStdout`, as foreign `console.log` does, come after what stdout holds. */
const afterPending = (stream: Stream): void => {
  const write = stream.write.bind(stream);
  stream.write = (chunk, ...rest) => {
    flushStdout();
    return write(chunk, ...rest);
  };
};

const stripNl = (text: string): string => text.replace(/\n$/, "");

/** Writes `text` to stderr, after what stdout holds so far. */
export const writeStderr = (text: string): void => {
  const p = host();
  if (p === undefined) console.error(stripNl(text));
  else {
    flushStdout();
    p.stderr.write(text);
  }
};

export const env = (name: string): string | undefined => host()?.env[name];

/** Every variable that is set, as pairs of its name and value. */
export const vars = (): Array<[string, string]> =>
  Object.entries(host()?.env ?? {}).filter((entry): entry is [string, string] => entry[1] !== undefined);

/** The variable `name`, removed so that the processes and workers this one starts do not inherit it. */
export const takeEnv = (name: string): string | undefined => {
  const p = host();
  const value = p?.env[name];
  if (p !== undefined && value !== undefined) Reflect.deleteProperty(p.env, name);
  return value;
};

export const setExitCode = (code: number): void => {
  const p = host();
  if (p !== undefined) p.exitCode = code;
};

export const onSignal = (signal: SignalName, handler: () => void): void => void host()?.on(signal, handler);

export const offSignal = (signal: SignalName, handler: () => void): void => void host()?.off(signal, handler);

/** `node:fs`; internal to Node.js stdout flushing and tracing (not exported so `cause.d.ts` stays Node-type-free). */
const nodeFs = () => {
  const fs = host()?.getBuiltinModule?.("node:fs");
  if (fs === undefined) throw new Error("node:fs is available only on Node.js");
  return fs;
};

/** Writes `text` to stdout at once: for the Effect adapter, whose fibers have no point where they go idle to write a buffer out. */
export const writeStdoutNow = (text: string): void => {
  const p = host();
  if (p === undefined) console.log(stripNl(text));
  else p.stdout.write(text);
};

export const writeStdout = (text: string): void => {
  const p = host();
  if (p === undefined) console.log(stripNl(text));
  else {
    if (!hooked) {
      hooked = true;
      // also on a crash: Node emits `exit` before it reports the exception on stderr
      p.on("exit", flushAtExit);
      afterPending(p.stdout);
      afterPending(p.stderr);
    }
    pending += text;
    if (pending.length >= STDOUT_LIMIT || (eachLine && text.endsWith("\n"))) flushStdout();
  }
};

export const args = (): Array<string> => {
  const argv: unknown = Reflect.get(Object(host()), "argv");
  return Array.isArray(argv) ? argv.slice(2).map(String) : [];
};

// Runtime trace (docs/formal/runtime.md): with FLICK_TRACE set to a file, each
// step of the owner contract is one JSON object per line.
const tracePath = /*#__PURE__*/ takeEnv("FLICK_TRACE") || "";

/** Whether events are written. */
export const tracing: boolean = tracePath !== "";

const traceFile: number | undefined = tracing ? nodeFs().openSync(tracePath, "w") : undefined;
let traceIds = 0;

/** A fresh id of an owner, a child, a layer or a foreign call. */
export const traceId = (): number => ++traceIds;

/** Writes one event. */
export const traceEvent = (event: Readonly<Record<string, string | number>>): void => {
  if (traceFile !== undefined) nodeFs().writeSync(traceFile, `${JSON.stringify(event)}\n`);
};

/**
 * By fiber, the site of what it acquires in a traced run: the Flick line of
 * the last call that passed it owner evidence (`traceCaller`).
 */
export const traceSites: WeakMap<object, string> = /*#__PURE__*/ new WeakMap<object, string>();

/**
 * The Flick line, `path:line`, of the call of `callee` running now, as the
 * source map names it; "" when that call is not Flick code, as in the
 * standard library, whose output has no source map.
 */
export const traceCaller = (callee: unknown): string => {
  // V8's `Error.captureStackTrace`: the stack above `callee`, not a host API;
  // one frame, as each one costs a source map lookup
  const capture: unknown = Reflect.get(Error, "captureStackTrace");
  if (typeof capture !== "function") return "";
  const limit: unknown = Reflect.get(Error, "stackTraceLimit");
  const holder: { stack?: string } = {};
  Reflect.set(Error, "stackTraceLimit", 1);
  try {
    Reflect.apply(capture, Error, [holder, callee]);
  } finally {
    Reflect.set(Error, "stackTraceLimit", limit);
  }
  const frame = holder.stack?.split("\n", 2)[1]?.trim() ?? "";
  // `at name (place)` or `at place`
  const open = frame.indexOf(" (");
  const place = frame.slice(open === -1 ? 3 : open + 2, frame.endsWith(")") ? -1 : undefined);
  const site = /^(.+\.fl):(\d+):\d+$/.exec(place);
  return site === null ? "" : `${site[1]}:${site[2]}`;
};

const tracedLayers = /*#__PURE__*/ new WeakMap<object, number>();

/** The id of a layer, given when it first builds. */
export const traceLayer = (layer: object): number => {
  let id = tracedLayers.get(layer);
  if (id === undefined) tracedLayers.set(layer, (id = traceId()));
  return id;
};

/**
 * Stress (`just stress`): with FLICK_STRESS set to a seed, each round of tasks
 * is shuffled and fibers give their turn at random (mulberry32), so that runs
 * take interleavings a plain run never does. The same seed gives the same choices.
 */
export const stressing = (): (() => number) | undefined => {
  const seed = env("FLICK_STRESS");
  if (seed === undefined || seed === "") return undefined;
  let a = (Number(seed) || 1) >>> 0;
  return () => {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = a;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4_294_967_296;
  };
};
