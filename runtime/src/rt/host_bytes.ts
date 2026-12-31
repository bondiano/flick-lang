// `Bytes` inside other data at a foreign call, in the values of this runtime.
import { err, ok, some } from "../core/data.ts";
import { bytesWithin } from "../core/host_bytes.ts";
import { mapped } from "./fiber_ops.ts";

export const hostBytes = /*#__PURE__*/ bytesWithin({
  some,
  ok,
  err,
  after: mapped,
  // oxlint-disable-next-line typescript/no-unsafe-type-assertion -- a task is a function of nothing here
  task: (task, f) => () => mapped((task as () => unknown)(), f),
});
