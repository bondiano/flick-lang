// The sites of a traced run (`traceSites` in cause.ts): the Flick line of a
// call, from the stack frame the source map names. Only the Node entries
// install them, so that a browser bundle keeps none of this.
import { traceSites, tracing } from "./cause.ts";

/**
 * Installs the sites when the run is traced, `fiber` naming the running
 * fiber of the runtime that installs them; a run that is not keeps none.
 */
export const installTraceSites = (fiber: () => object): void => {
  if (!tracing) return;
  const sites = new WeakMap<object, string>();
  traceSites.note = (callee) => {
    // one frame, the caller of `callee`, as each frame costs a source map lookup
    const holder: { stack?: string } = {};
    const limit = Error.stackTraceLimit;
    Error.stackTraceLimit = 1;
    Error.captureStackTrace(holder, callee);
    Error.stackTraceLimit = limit;
    // `at name (path:line:column)` or `at path:line:column`; a path that is not .fl is not Flick code
    const site = /(?:\(|at )([^()]+\.fl):(\d+):\d+\)?$/.exec(holder.stack ?? "");
    if (site !== null) sites.set(fiber(), `${site[1]}:${site[2]}`);
  };
  traceSites.read = () => sites.get(fiber());
};
