// `ChildProcess` on Flick's own runtime over `node:child_process` via
// `getBuiltinModule`: commands are immutable descriptions, each spawned
// command runs in its own POSIX process group, stdout/stderr are bounded
// paused-mode rt streams, and closing the owning scope terminates the process
// group once and reaps it.
import type * as Cp from "node:child_process";
import type { Readable } from "node:stream";

import { type Option } from "../../core/data.ts";
import { Raise, fail, raise } from "../cause.ts";
import { type Duration, durationHooks } from "../duration.ts";
import { type Run, Suspend, currentFiber, currentOwner, exitOf } from "../fiber.ts";
import { flushStdout } from "../host.ts";
import { nodeChildProcess, nodeProcess } from "../node/builtins.ts";
import { fromNodeReadable } from "../node/streams.ts";
import { addTo } from "../owner.ts";
import { processHooks } from "../runner/host.ts";
import type { RtStream } from "../stream/pull_core.ts";
import { runCollect, splitLines, streamEmpty } from "../stream/stream_core.ts";
import { fromArray } from "../stream/stream_basic.ts";
import { systemError, systemErrorFromNode } from "./PlatformError.ts";

const noop = (): void => undefined;

// ---------------------------------------------------------------------------
// Immutable command descriptions
// ---------------------------------------------------------------------------

interface SingleSpec {
  readonly program: string;
  readonly args: ReadonlyArray<string>;
  readonly cwd?: string | undefined;
  readonly env?: ReadonlyArray<readonly [string, string]> | undefined;
  readonly stdin?: string | undefined;
  readonly inherit: boolean;
}

export class ProcCommand {
  readonly single: SingleSpec | undefined;
  readonly left: ProcCommand | undefined;
  readonly right: ProcCommand | undefined;

  constructor(single: SingleSpec | undefined, left?: ProcCommand, right?: ProcCommand) {
    this.single = single;
    this.left = left;
    this.right = right;
  }

  each(f: (s: SingleSpec) => SingleSpec): ProcCommand {
    if (this.left !== undefined && this.right !== undefined) {
      return new ProcCommand(undefined, this.left.each(f), this.right.each(f));
    }
    if (this.single === undefined) throw new TypeError("invalid ProcCommand");
    return new ProcCommand(f(this.single));
  }

  first(f: (s: SingleSpec) => SingleSpec): ProcCommand {
    if (this.left !== undefined && this.right !== undefined) {
      return new ProcCommand(undefined, this.left.first(f), this.right);
    }
    return this.each(f);
  }

  last(f: (s: SingleSpec) => SingleSpec): ProcCommand {
    if (this.left !== undefined && this.right !== undefined) {
      return new ProcCommand(undefined, this.left, this.right.last(f));
    }
    return this.each(f);
  }

  commands(): Array<SingleSpec> {
    if (this.left !== undefined && this.right !== undefined) {
      return [...this.left.commands(), ...this.right.commands()];
    }
    return this.single === undefined ? [] : [this.single];
  }

  text(): string {
    return this.commands()
      .map((c) => (c.args.length === 0 ? c.program : `${c.program} ${c.args.join(" ")}`))
      .join(" | ");
  }
}

export const isProcCommand = (value: unknown): value is ProcCommand => value instanceof ProcCommand;

const commandOf = (value: unknown): ProcCommand => {
  if (value instanceof ProcCommand) return value;
  throw new TypeError("not a ChildProcess.Command of this runtime");
};

export const flickMake = (program: string, args: ReadonlyArray<string>): ProcCommand =>
  new ProcCommand({ program, args: [...args], inherit: false });

export const setCwd =
  (cwd: string) =>
  (self: ProcCommand): ProcCommand =>
    commandOf(self).each((c) => ({ ...c, cwd }));

export const flickSetEnv = (
  pairs: ReadonlyArray<readonly [string, string]>,
  self: ProcCommand,
): ProcCommand =>
  commandOf(self).each((c) => ({
    ...c,
    env: c.env === undefined ? [...pairs] : [...c.env, ...pairs],
  }));

export const flickPrefix = (
  program: string,
  args: ReadonlyArray<string>,
  self: ProcCommand,
): ProcCommand =>
  commandOf(self).first((c) => ({
    ...c,
    program,
    args: [...args, c.program, ...c.args],
  }));

export const pipeTo =
  (that: ProcCommand) =>
  (self: ProcCommand): ProcCommand =>
    new ProcCommand(undefined, commandOf(self), commandOf(that));

export const flickSetStdin = (text: string, self: ProcCommand): ProcCommand =>
  commandOf(self).first((c) => ({ ...c, stdin: text }));

export const flickInheritOutput = (self: ProcCommand): ProcCommand =>
  commandOf(self).last((c) => ({ ...c, inherit: true }));

// ---------------------------------------------------------------------------
// Running process handle & POSIX process-group lifecycle
// ---------------------------------------------------------------------------

interface SpawnedStage {
  readonly child: Cp.ChildProcess;
  readonly pid: number;
  readonly detached: boolean;
  exited: boolean;
  exitCode: number | null;
  exitSignal: NodeJS.Signals | null;
  readonly exitPromise: Promise<void>;
}

const isPosix = (): boolean => nodeProcess().platform !== "win32";

const signalStage = (stage: SpawnedStage, signal: string): Error | undefined => {
  const proc = nodeProcess();
  try {
    if (stage.detached && stage.pid > 0) {
      proc.kill(-stage.pid, signal);
    } else {
      // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- Node validates the signal name at runtime
      stage.child.kill(signal as NodeJS.Signals);
    }
    return undefined;
  } catch (err) {
    const code: unknown = typeof err === "object" && err !== null ? Reflect.get(err, "code") : undefined;
    if (code === "ESRCH") return undefined;
    return err instanceof Error ? err : new Error(String(err));
  }
};

const isStageGroupAlive = (stage: SpawnedStage): boolean => {
  if (!stage.detached || stage.pid <= 0) return !stage.exited;
  try {
    nodeProcess().kill(-stage.pid, 0);
    return true;
  } catch (err) {
    const code: unknown = typeof err === "object" && err !== null ? Reflect.get(err, "code") : undefined;
    // EPERM on macOS means a member (possibly zombie) still exists in the group.
    return code === "EPERM";
  }
};

const waitStageExit = (stage: SpawnedStage): Suspend =>
  new Suspend((resolve) => {
    if (stage.exited) {
      resolve(undefined);
      return undefined;
    }
    let active = true;
    void stage.exitPromise.then(() => {
      if (active) resolve(undefined);
    });
    return () => {
      active = false;
    };
  });

const waitPromiseWithTimeout = (promise: Promise<void>, limitMs: number): Suspend =>
  new Suspend((resolve) => {
    let settled = false;
    const timer = setTimeout(() => {
      if (settled) return;
      settled = true;
      resolve(false);
    }, Math.max(0, limitMs));
    void promise.then(() => {
      if (settled) return;
      settled = true;
      clearTimeout(timer);
      resolve(true);
    });
    return () => {
      settled = true;
      clearTimeout(timer);
    };
  });

const sleepRealMs = (ms: number): Suspend =>
  new Suspend((resolve) => {
    const timer = setTimeout(() => resolve(undefined), Math.max(0, ms));
    return () => clearTimeout(timer);
  });

export class RtChildProcess {
  readonly command: ProcCommand;
  readonly stages: ReadonlyArray<SpawnedStage>;
  readonly last: SpawnedStage;
  readonly allExited: Promise<void>;
  readonly stdoutStream: Readable | null;
  readonly stderrStream: Readable | null;
  private stdoutTaken = false;
  private stderrTaken = false;

  constructor(command: ProcCommand, stages: ReadonlyArray<SpawnedStage>) {
    const last = stages[stages.length - 1];
    if (last === undefined) throw new TypeError("ChildProcess requires at least one stage");
    this.command = command;
    this.stages = stages;
    this.last = last;
    this.allExited = Promise.all(stages.map((s) => s.exitPromise)).then(() => undefined);
    this.stdoutStream = this.last.child.stdout;
    this.stderrStream = this.last.child.stderr;
  }

  isRunning(): boolean {
    return !this.last.exited;
  }

  anyGroupAlive(): boolean {
    for (const s of this.stages) {
      if (isStageGroupAlive(s)) return true;
    }
    return false;
  }

  drainUnclaimed(): void {
    if (!this.stdoutTaken && this.stdoutStream !== null && !this.stdoutStream.destroyed) {
      this.stdoutStream.off("readable", noop);
      this.stdoutStream.resume();
    }
    if (!this.stderrTaken && this.stderrStream !== null && !this.stderrStream.destroyed) {
      this.stderrStream.off("readable", noop);
      this.stderrStream.resume();
    }
  }

  drainStderr(): void {
    if (!this.stderrTaken && this.stderrStream !== null && !this.stderrStream.destroyed) {
      this.stderrStream.off("readable", noop);
      this.stderrStream.resume();
    }
  }

  destroyStreams(): void {
    if (this.stdoutStream !== null && !this.stdoutStream.destroyed) {
      this.stdoutStream.on("error", noop);
      this.stdoutStream.destroy();
    }
    if (this.stderrStream !== null && !this.stderrStream.destroyed) {
      this.stderrStream.on("error", noop);
      this.stderrStream.destroy();
    }
  }

  claimStdout(): Readable | null {
    this.stdoutTaken = true;
    return this.stdoutStream;
  }

  claimStderr(): Readable | null {
    this.stderrTaken = true;
    return this.stderrStream;
  }
}

const handleOf = (value: unknown): RtChildProcess => {
  if (value instanceof RtChildProcess) return value;
  throw new TypeError("not a ChildProcess handle of this runtime");
};

function* settleProcess(proc: RtChildProcess, limitMs: number): Run {
  const deadline = Date.now() + limitMs;
  const exited = Boolean(yield waitPromiseWithTimeout(proc.allExited, limitMs));
  if (!exited) return false;
  for (const stage of proc.stages) {
    while (isStageGroupAlive(stage)) {
      const left = deadline - Date.now();
      if (left <= 0) return false;
      yield sleepRealMs(Math.min(left, 10));
    }
  }
  return true;
}

function* terminateProcess(proc: RtChildProcess, signal: string, forceAfterMs: number): Run {
  for (let i = proc.stages.length - 1; i >= 0; i--) {
    const stage = proc.stages[i];
    if (stage !== undefined && (!stage.exited || isStageGroupAlive(stage))) {
      const err = signalStage(stage, signal);
      if (err !== undefined && proc.isRunning()) {
        return raise(fail(systemErrorFromNode(err, "ChildProcess", "kill", proc.command.text(), "kill")));
      }
    }
  }
  if (forceAfterMs <= 0) {
    yield waitStageExit(proc.last);
    yield settleProcess(proc, 1000);
  } else {
    const settled = Boolean(yield settleProcess(proc, forceAfterMs));
    if (!settled) {
      for (const stage of proc.stages) {
        signalStage(stage, "SIGKILL");
      }
      yield settleProcess(proc, 1000);
    }
  }
  yield waitStageExit(proc.last);
  return undefined;
}

function* cleanupChildScope(proc: RtChildProcess): Run {
  if (proc.isRunning() || proc.anyGroupAlive()) {
    yield exitOf(() => terminateProcess(proc, "SIGTERM", 0));
  }
  proc.destroyStreams();
  return undefined;
}

const spawnStagePromise = (
  spec: SingleSpec,
  prevStdout: Readable | null,
  lastOne: boolean,
  detached: boolean,
): Promise<SpawnedStage> =>
  new Promise((resolve, reject) => {
    const cp = nodeChildProcess();
    const proc = nodeProcess();
    const needsStdinPipe = spec.stdin !== undefined || prevStdout !== null;
    const stdinMode = needsStdinPipe ? "pipe" : "ignore";
    const stdoutMode = lastOne && spec.inherit ? "inherit" : "pipe";
    const stderrMode = lastOne ? (spec.inherit ? "inherit" : "pipe") : "ignore";
    const env =
      spec.env === undefined
        ? proc.env
        : { ...proc.env, ...Object.fromEntries(spec.env) };

    const child = cp.spawn(spec.program, [...spec.args], {
      cwd: spec.cwd,
      env,
      detached,
      stdio: [stdinMode, stdoutMode, stderrMode],
      windowsHide: true,
    });
    // Node child_process pipes auto-resume into discarding flowing mode on the
    // next tick unless a `readable` listener is attached synchronously. Keeping
    // them in paused mode preserves output until claimed and applies OS pipe
    // backpressure so unread output stays bounded.
    if (child.stdout !== null) child.stdout.on("readable", noop);
    if (child.stderr !== null) child.stderr.on("readable", noop);

    let settled = false;
    let exited = false;
    let exitCode: number | null = null;
    let exitSignal: NodeJS.Signals | null = null;
    let resolveExit!: () => void;
    const exitPromise = new Promise<void>((res) => {
      resolveExit = res;
    });

    child.once("exit", (code, signal) => {
      exited = true;
      exitCode = code;
      exitSignal = signal;
      stage.exited = true;
      stage.exitCode = code;
      stage.exitSignal = signal;
      resolveExit();
    });

    const stage: SpawnedStage = {
      child,
      pid: 0,
      detached,
      exited,
      exitCode,
      exitSignal,
      exitPromise,
    };

    const onError = (err: Error): void => {
      if (!settled) {
        settled = true;
        exited = true;
        stage.exited = true;
        resolveExit();
        reject(err);
      }
    };

    const onSpawn = (): void => {
      if (settled) return;
      settled = true;
      child.off("error", onError);
      child.on("error", noop);
      // Set the real pid now that the process has spawned.
      (stage as { pid: number }).pid = child.pid ?? 0;
      if (child.stdin !== null) {
        child.stdin.on("error", noop);
        if (spec.stdin !== undefined) {
          child.stdin.end(spec.stdin);
        } else if (prevStdout !== null) {
          prevStdout.on("error", noop);
          prevStdout.off("readable", noop);
          prevStdout.pipe(child.stdin);
        }
      }
      resolve(stage);
    };

    child.once("error", onError);
    child.once("spawn", onSpawn);
  });

/** Starts `command` inside the caller's scope (`Host.Process.spawn`). */
export function* flickSpawn(command: ProcCommand): Run {
  const cmd = commandOf(command);
  const owner = currentOwner();
  if (owner === undefined) throw new Error("ChildProcess.spawn requires a scope");
  const specs = cmd.commands();
  const detached = isPosix();
  const fiber = currentFiber();
  fiber.mask++;
  const stages: Array<SpawnedStage> = [];
  try {
    let prevStdout: Readable | null = null;
    for (let i = 0; i < specs.length; i++) {
      const spec = specs[i];
      if (spec === undefined) continue;
      const lastOne = i === specs.length - 1;
      if (lastOne && spec.inherit) flushStdout();
      let stage: SpawnedStage;
      try {
        // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- Promise resolves to SpawnedStage
        stage = (yield new Suspend((resolve, reject) => {
          void spawnStagePromise(spec, prevStdout, lastOne, detached).then(resolve, reject);
          return undefined;
        })) as SpawnedStage;
      } catch (err) {
        for (let j = stages.length - 1; j >= 0; j--) {
          const started = stages[j];
          if (started !== undefined) signalStage(started, "SIGKILL");
        }
        if (err instanceof Raise) throw err;
        return raise(fail(systemErrorFromNode(err, "ChildProcess", "spawn", cmd.text(), "spawn")));
      }
      stages.push(stage);
      prevStdout = lastOne ? null : stage.child.stdout;
    }
    const handle = new RtChildProcess(cmd, stages);
    addTo(owner, () => cleanupChildScope(handle), true);
    return handle;
  } finally {
    fiber.mask--;
  }
}

export const flickPid = (handle: unknown): number => handleOf(handle).last.pid | 0;

export function* flickWait(handle: unknown): Run {
  const proc = handleOf(handle);
  proc.drainUnclaimed();
  yield waitStageExit(proc.last);
  if (proc.last.exitSignal !== null) {
    return raise(
      fail(
        systemError("UnknownError", "ChildProcess", "exitCode", {
          description: `Process interrupted due to receipt of signal: '${proc.last.exitSignal}'`,
          pathOrDescriptor: proc.command.text(),
        }),
      ),
    );
  }
  return (proc.last.exitCode ?? 0) | 0;
}

export const flickIsRunning = (handle: unknown): boolean => handleOf(handle).isRunning();

export const flickKill = (handle: unknown): Run => terminateProcess(handleOf(handle), "SIGTERM", 0);

export const flickKillWith = (
  options: { readonly signal: string; readonly force_after: Option<Duration> },
  handle: unknown,
): Run => {
  const proc = handleOf(handle);
  const forceAfterMs =
    options.force_after._tag === "Some" ? Math.max(0, durationHooks.millis(options.force_after.value)) : 0;
  return terminateProcess(proc, options.signal, forceAfterMs);
};

export const flickStdout = (handle: unknown): RtStream => {
  const proc = handleOf(handle);
  const stream = proc.claimStdout();
  if (stream === null) return streamEmpty;
  return fromNodeReadable(
    () => stream,
    (err) => systemErrorFromNode(err, "ChildProcess", "stdout", proc.command.text(), "read"),
  );
};

export const flickStderr = (handle: unknown): RtStream => {
  const proc = handleOf(handle);
  const stream = proc.claimStderr();
  if (stream === null) return streamEmpty;
  return fromNodeReadable(
    () => stream,
    (err) => systemErrorFromNode(err, "ChildProcess", "stderr", proc.command.text(), "read"),
  );
};

export function* flickOutputString(handle: unknown): Run {
  const proc = handleOf(handle);
  proc.drainStderr();
  const stream = proc.claimStdout();
  if (stream === null) return "";
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- runCollect over byte stream resolves to chunk list
  const chunks = (yield runCollect(
    fromNodeReadable(
      () => stream,
      (err) => systemErrorFromNode(err, "ChildProcess", "stdout", proc.command.text(), "read"),
    ),
  )) as ReadonlyArray<ReadonlyArray<number>>;
  let total = 0;
  for (const c of chunks) total += c.length;
  const buf = new Uint8Array(total);
  let offset = 0;
  for (const c of chunks) {
    for (const byte of c) buf[offset++] = byte;
  }
  return new TextDecoder().decode(buf);
}

export function* flickOutputLines(handle: unknown): Run {
  const text = String(yield flickOutputString(handle));
  return yield runCollect(splitLines(fromArray([text])));
}

processHooks.rtSpawn = (command: unknown): unknown =>
  isProcCommand(command) ? flickSpawn(command) : undefined;
