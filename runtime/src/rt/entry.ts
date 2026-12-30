// The entry runner: runs `main : Unit ->{none; AppError} Unit` under the root
// owner. SIGINT and SIGTERM interrupt it and close the root owner by the same
// protocol; the exit code is known only after cleanup.
import {
  type Cause,
  type Exit,
  args,
  env,
  flushStdout,
  hasDies,
  hasInterruptsOnly,
  isDie,
  isFail,
  offSignal,
  onSignal,
  setExitCode,
  takeEnv,
  traceEvent,
  tracing,
  vars,
  writeStderr,
  writeStdout,
} from "./cause.ts";
import { Under, currentCtx, currentFiber, extend, forkNow, readOwnerEvidence } from "./fiber.ts";
import { service } from "./handle.ts";
import { reportedDefects, traceExit, withOwner, within } from "./owner.ts";
import { installTraceSites } from "./trace_sites.ts";

type Signal = "SIGINT" | "SIGTERM";

// Precomputed `tag("Prelude.AppError.AppError")` (tested in rt-entry.test.ts) so
// startup avoids loading `../tags.ts`.
const APP_ERROR = "AppError#1ca423e9678a";

/** The text of a failure: an `Error`'s stack, else its message, else JSON. */
const describe = (u: unknown): string => {
  if (u instanceof Error) {
    // frames from the driver on say nothing about the program
    const frames = (u.stack ?? `${u.name}: ${u.message}`).split("\n");
    const end = frames.findIndex((line) => /Generator\.(?:next|throw)|\/rt\/fiber\.[jt]s/.test(line));
    const own = (end < 0 ? frames : frames.slice(0, end)).join("\n");
    return u.cause === undefined ? own : `${own} {\n  [cause]: ${describe(u.cause)}\n}`;
  }
  if (typeof u === "string") return u;
  const message: unknown = typeof u === "object" && u !== null ? Reflect.get(u, "message") : undefined;
  if (typeof message === "string") return message;
  try {
    return JSON.stringify(u) ?? String(u);
  } catch {
    // circular or non-serializable value: fall through to String(u)
  }
  return String(u);
};

/** What went wrong in `cause`, one failure or defect after another. */
export const pretty = (cause: Cause): string => {
  const failures = cause.reasons.flatMap((r) =>
    isFail(r) ? [describe(r.error)] : isDie(r) ? [describe(r.defect)] : [],
  );
  return failures.length > 0 ? failures.join("\n") : "InterruptError: All fibers interrupted without error";
};

const appMessage = (cause: Cause): string | undefined => {
  if (hasDies(cause)) return undefined;
  for (const r of cause.reasons) {
    if (!isFail(r) || typeof r.error !== "object" || r.error === null || Reflect.get(r.error, "_tag") !== APP_ERROR) continue;
    const msg: unknown = Reflect.get(Object(Reflect.get(r.error, "_0")), "message");
    if (typeof msg === "string") return msg;
  }
  return undefined;
};

/** The exit code of `exit`, reporting what went wrong on stderr. */
export const conclude = (exit: Exit, signal: Signal | undefined, defects: ReadonlyArray<Cause>): number => {
  for (const cause of defects) writeStderr(`error: a supervisor failed\n${pretty(cause)}\n`);
  const { cause } = exit;
  if (cause === undefined) return defects.length > 0 ? 1 : 0;
  if (hasInterruptsOnly(cause)) {
    if (signal && defects.length === 0) return signal === "SIGINT" ? 130 : 143;
    writeStderr(signal ? "" : "error: main was interrupted\n");
    return 1;
  }
  const message = appMessage(cause);
  writeStderr(message === undefined ? `${pretty(cause)}\n` : `error: ${message}\n`);
  return 1;
};

/** What runs after `main` and its cleanup, before the exit code is set: a client of the DevTools sends what is left. */
export const mainHooks: Array<() => Promise<void>> = [];

/**
 * Runs `main` and sets the exit code: 0 on success, 1 on a typed failure, a
 * defect or a failed cleanup, 130 or 143 when only a signal stopped it and
 * cleanup succeeded. A shutdown that takes long is reported on stderr.
 */
export const runMain = async (main: (input: undefined) => unknown): Promise<void> => {
  installTraceSites(currentFiber);
  const memoryLog = takeEnv("FLICK_MEMORY");
  const notice = Number(env("FLICK_SHUTDOWN_NOTICE_MS") ?? 2000);
  let fiber: ReturnType<typeof forkNow> | undefined;
  let signalled: Signal | undefined;
  let timer: NodeJS.Timeout | undefined;
  const stop = (name: Signal) => (): void => {
    if (signalled !== undefined) return;
    signalled = name;
    timer = setTimeout(() => writeStderr("shutting down: waiting for cleanup to finish\n"), notice);
    timer.unref();
    fiber?.interrupt(-1);
  };
  const onInt = stop("SIGINT");
  const onTerm = stop("SIGTERM");
  onSignal("SIGINT", onInt);
  onSignal("SIGTERM", onTerm);
  let keepAlive: NodeJS.Timeout | undefined;
  let exit: Exit;
  try {
    const started = forkNow(() => withOwner(() => main(undefined), "main"), currentCtx());
    fiber = started;
    if (started.exit !== undefined) {
      exit = started.exit;
    } else {
      // a fiber waiting on nothing but a signal must not let the process exit
      keepAlive = setInterval(() => {}, 2 ** 30);
      exit = await new Promise<Exit>((resolve) => {
        started.observe(resolve);
      });
    }
  } finally {
    clearTimeout(timer);
    clearInterval(keepAlive);
    offSignal("SIGINT", onInt);
    offSignal("SIGTERM", onTerm);
  }
  if (mainHooks.length > 0) await Promise.all(mainHooks.map((finish) => finish()));
  flushStdout();
  if (tracing) traceEvent({ e: "exit", x: traceExit(exit) });
  setExitCode(conclude(exit, signalled, reportedDefects()));
  if (memoryLog) (await import("./memory_log.ts")).writeMemoryLog(memoryLog);
};

// Live `Host.*` service implementations for Flick's own runtime runners, one
// export per service, co-located with `runMain` so a launcher loads one module.

/** A live service: its tag and its implementation. */
export type HostService = readonly [object, unknown];

const NONE = /*#__PURE__*/ Object.freeze({ _tag: "None" });
const toNanos = (ms: number): bigint => BigInt(Math.round(ms * 1e6));

const stdoutLine = (text: string): void => { writeStdout(`${text}\n`); };
const stderrLine = (text: string): void => { writeStderr(`${text}\n`); };
const stdoutWrite = writeStdout;
const platformArgs = (): ReadonlyArray<string> => args();
const platformEnv = (name: string) => {
  const value = env(name);
  return value === undefined ? NONE : { _tag: "Some", value };
};
const platformVars = (): ReadonlyArray<readonly [string, string]> => vars();

export const hostConsole: HostService = [
  /*#__PURE__*/ service("Host.Console"),
  { stdout_line: stdoutLine, stderr_line: stderrLine, stdout_write: stdoutWrite },
];

/** Optional hooks filled when `rt/clock` or `rt/effect/Random` loads (test clocks & seeded random). */
export const hostClockHooks: {
  millis?: (() => number) | undefined;
  nanos?: (() => bigint) | undefined;
  monotonic?: (() => bigint) | undefined;
} = {};

export const hostRandomHooks: {
  next?: (() => number) | undefined;
} = {};

export const hostClock: HostService = [
  /*#__PURE__*/ service("Host.Clock"),
  {
    current_time_millis: (): number => hostClockHooks.millis?.() ?? Date.now(),
    current_time_nanos: (): bigint => hostClockHooks.nanos?.() ?? toNanos(performance.timeOrigin + performance.now()),
    monotonic_time_nanos: (): bigint => hostClockHooks.monotonic?.() ?? toNanos(performance.now()),
  },
];

export const hostRandom: HostService = [
  /*#__PURE__*/ service("Host.Random"),
  { next: (): number => hostRandomHooks.next?.() ?? Math.random() },
];

export const hostEnvironment: HostService = [
  /*#__PURE__*/ service("Host.Environment"),
  { env: platformEnv, vars: platformVars },
];

export const hostArguments: HostService = [/*#__PURE__*/ service("Host.Arguments"), { args: platformArgs }];

/**
 * How `hostProcess` starts a command: `rtSpawn` is registered by
 * `rt/effect/ChildProcess` when loaded (avoiding pulling streams into every
 * runner's startup graph), and `spawn` is filled by the Effect adapter for
 * adapter-created commands.
 */
export const processHooks: {
  rtSpawn?: ((command: unknown) => unknown) | undefined;
  spawn: ((command: unknown) => unknown) | undefined;
} = { spawn: undefined };

/** `Host.Process.spawn` of the live service. */
export const processSpawn = (command: unknown): unknown => {
  // a child that inherits stdout writes to it directly, after what this process printed
  flushStdout();
  const rt = processHooks.rtSpawn?.(command);
  if (rt !== undefined) return rt;
  if (processHooks.spawn === undefined) throw new Error("`Host.Process` needs the Effect adapter, `@flick-lang/effect-ts`");
  return processHooks.spawn(command);
};

// the child belongs to the scope the caller's stage acquires into, as for a compiled foreign
export const hostProcess: HostService = [
  /*#__PURE__*/ service("Host.Process"),
  { spawn: (command: unknown): unknown => within(readOwnerEvidence(), () => processSpawn(command)) },
];

export const browserLiveServices: ReadonlyArray<HostService> = [hostConsole, hostClock, hostRandom];

export const hostLiveServices: ReadonlyArray<HostService> = [
  hostConsole,
  hostClock,
  hostRandom,
  hostEnvironment,
  hostArguments,
  hostProcess,
];

/**
 * `main` with `services` as its root: what the launcher of a `main` without a
 * runner passes `runMain`, the services that `main` names. It runs under the
 * root owner; what `main` provides itself is inner, so it wins.
 */
export const withHost =
  <I>(services: ReadonlyArray<HostService>, main: (input: I) => unknown) =>
  (input: I): Under =>
    new Under(services.reduce((ctx, [key, impl]) => extend(ctx, key, impl), currentCtx()), () => main(input));
