// Reads and runs the state machines of a module. The reader is a module of its own
// beside the compiler, and only the view that draws them loads it.
import init, { Session, install_builtin_interfaces } from "./wasm/flick_machines.js";
import { loadCompiler } from "./builtin-interfaces.ts";
import type { Reply, Request } from "./compiler.worker.ts";
import { Surroundings } from "./session.ts";

const around = new Surroundings(() => new Session());
let ready: Promise<void> | undefined;
/** What the session has read: a run of the same text needs no analysis again. */
let read = "";

onmessage = async ({ data }: MessageEvent<Request>) => {
  try {
    if (data.action !== "machines" && data.action !== "simulate") throw new Error(`The reader of machines has no ${data.action}`);
    await (ready ??= loadCompiler(init, install_builtin_interfaces));
    around.surround(data.modules);
    const session = await around.select(data.packages);
    const next = JSON.stringify([data.packages, data.modules, data.source]);
    if (next !== read) {
      // a failure on the way leaves nothing read
      read = "";
      session.update(data.source);
      read = next;
    }
    const result = data.action === "machines" ? session.machines() : session.simulate(data.run);
    postMessage({ id: data.id, result } satisfies Reply);
  } catch (error) {
    postMessage({ error: error instanceof Error ? error.message : String(error) } satisfies Reply);
  }
};
