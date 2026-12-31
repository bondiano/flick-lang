// Reads the state machines of a module. The reader is a module of its own
// beside the compiler, and only the view that draws them loads it.
import init, { Session, install_builtin_interfaces } from "./wasm/flick_machines.js";
import { loadCompiler } from "./builtin-interfaces.ts";
import type { Reply, Request } from "./compiler.worker.ts";
import { Surroundings } from "./session.ts";

const around = new Surroundings(() => new Session());
let ready: Promise<void> | undefined;

onmessage = async ({ data }: MessageEvent<Request>) => {
  try {
    if (data.action !== "machines") throw new Error(`The reader of machines has no ${data.action}`);
    await (ready ??= loadCompiler(init, install_builtin_interfaces));
    around.surround(data.modules);
    const session = await around.select(data.packages);
    session.update(data.source);
    postMessage({ id: data.id, result: session.machines() } satisfies Reply);
  } catch (error) {
    postMessage({ error: error instanceof Error ? (error.stack ?? error.message) : String(error) } satisfies Reply);
  }
};
