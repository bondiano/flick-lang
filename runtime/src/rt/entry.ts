// The entry runner: runs `main : Unit ->{none; AppError} Unit` under the root
// owner. SIGINT and SIGTERM interrupt it and close the root owner by the same
// protocol; the exit code is known only after cleanup.
import { tag } from "../tags.ts";
import { type Cause, type Exit, hasDies, hasInterruptsOnly, isDie, isFail } from "./cause.ts";
import { currentCtx, forkNow } from "./fiber.ts";
import { env, flushStdout, offSignal, onSignal, setExitCode, traceEvent, tracing, writeStderr } from "./host.ts";
import { reportedDefects, traceExit, withOwner } from "./owner.ts";

type Signal = "SIGINT" | "SIGTERM";

const APP_ERROR = /*#__PURE__*/ tag("Prelude.AppError.AppError");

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
  const fiber = forkNow(() => withOwner(() => main(undefined), "main"), currentCtx());
  let { exit } = fiber;
  let signalled: Signal | undefined;
  if (exit === undefined) {
    const notice = Number(env("FLICK_SHUTDOWN_NOTICE_MS") ?? 2000);
    let timer: NodeJS.Timeout | undefined;
    const stop = (name: Signal) => (): void => {
      if (signalled !== undefined) return;
      signalled = name;
      timer = setTimeout(() => writeStderr("shutting down: waiting for cleanup to finish\n"), notice);
      timer.unref();
      fiber.interrupt(-1);
    };
    const onInt = stop("SIGINT");
    const onTerm = stop("SIGTERM");
    onSignal("SIGINT", onInt);
    onSignal("SIGTERM", onTerm);
    // a fiber waiting on nothing but a signal must not let the process exit
    const keepAlive = setInterval(() => {}, 2 ** 30);
    exit = await new Promise<Exit>((resolve) => {
      fiber.observe(resolve);
    });
    clearTimeout(timer);
    clearInterval(keepAlive);
    offSignal("SIGINT", onInt);
    offSignal("SIGTERM", onTerm);
  }
  if (mainHooks.length > 0) await Promise.all(mainHooks.map((finish) => finish()));
  flushStdout();
  if (tracing) traceEvent({ e: "exit", x: traceExit(exit) });
  setExitCode(conclude(exit, signalled, reportedDefects()));
};
