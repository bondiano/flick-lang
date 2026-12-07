// Live `Host.*` service implementations for Flick's own runtime runners, one
// export per service, so a launcher imports only those its `main` names.
import { Under, currentCtx, extend, readOwnerEvidence } from "../fiber.ts";
import { service } from "../handle.ts";
import { args, env, flushStdout, vars, writeStderr, writeStdout } from "../host.ts";
import { within } from "../owner.ts";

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
