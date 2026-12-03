// The host a program runs on: Node.js, or a browser or worker, where the
// standard streams are the console and there are no signals or files.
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

/** Writes `text` to stderr, after what stdout holds so far. */
export const writeStderr = (text: string): void => {
  const p = host();
  if (p === undefined) console.error(text.replace(/\n$/, ""));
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
  if (value !== undefined) Reflect.deleteProperty(p?.env ?? {}, name);
  return value;
};

export const setExitCode = (code: number): void => {
  const p = host();
  if (p !== undefined) p.exitCode = code;
};

export const onSignal = (signal: SignalName, handler: () => void): void => void host()?.on(signal, handler);

export const offSignal = (signal: SignalName, handler: () => void): void => void host()?.off(signal, handler);

/** `node:fs`; the trace is written only on Node.js. */
export const nodeFs = () => {
  const fs = host()?.getBuiltinModule?.("node:fs");
  if (fs === undefined) throw new Error("node:fs is available only on Node.js");
  return fs;
};

/** Writes `text` to stdout at once: for the Effect adapter, whose fibers have no point where they go idle to write a buffer out. */
export const writeStdoutNow = (text: string): void => {
  const p = host();
  if (p === undefined) console.log(text.replace(/\n$/, ""));
  else p.stdout.write(text);
};

export const writeStdout = (text: string): void => {
  const p = host();
  if (p === undefined) console.log(text.replace(/\n$/, ""));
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
