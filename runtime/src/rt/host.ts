// The host a program runs on: re-exported from `./cause.ts` so the rt startup
// graph avoids an extra module while preserving the `@flick-lang/runtime/rt/host` subpath.
export {
  args,
  env,
  flushEachLine,
  flushStdout,
  offSignal,
  onSignal,
  setExitCode,
  stressing,
  takeEnv,
  traceCaller,
  traceEvent,
  traceId,
  traceLayer,
  tracing,
  vars,
  writeStderr,
  writeStdout,
  writeStdoutNow,
} from "./cause.ts";

/** `node:fs`; kept here so `cause.d.ts` stays free of `@types/node` references. */
export const nodeFs = () => {
  const host = (globalThis as { process?: { getBuiltinModule?: NodeJS.Process["getBuiltinModule"] } }).process;
  const fs = host?.getBuiltinModule?.("node:fs");
  if (fs === undefined) throw new Error("node:fs is available only on Node.js");
  return fs;
};
