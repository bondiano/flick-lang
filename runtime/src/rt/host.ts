// The host a program runs on: re-exported from `./cause.ts` so the rt startup
// graph avoids an extra module while preserving the `@flick-lang/runtime/rt/host` subpath.
export {
  args,
  env,
  flushEachLine,
  flushStdout,
  nodeFs,
  offSignal,
  onSignal,
  setExitCode,
  stressing,
  takeEnv,
  traceEvent,
  traceId,
  traceLayer,
  tracing,
  vars,
  writeStderr,
  writeStdout,
  writeStdoutNow,
} from "./cause.ts";
