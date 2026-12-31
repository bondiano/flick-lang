// Preloaded with `node --import` to log what a run took: when the process
// ends, the file `FLICK_MEMORY` names gets what the runtime counted (usage.ts)
// and what the engine still holds, as one JSON object that
// `flick build --memory-report` reads. A module of its own, so no built
// program carries it.
import { usage } from "../../usage.ts";
import { takeEnv, writeStderr } from "../cause.ts";

type Process = NodeJS.Process;

const MANIFEST = ".flick-backend.cbor";

/**
 * The identity of the program in `dir`: the SHA-256 of the paths and digests of
 * its modules and of the manifest of its build, which pins the runtime.
 */
const identity = (host: Process, dir: string): string => {
  const fs = host.getBuiltinModule("node:fs");
  const { createHash } = host.getBuiltinModule("node:crypto");
  const files: Array<Buffer> = [];
  const walk = (inside: string): void => {
    for (const entry of fs.readdirSync(`${dir}/${inside}`, { withFileTypes: true })) {
      const path = inside + entry.name;
      if (entry.isDirectory()) {
        if (entry.name !== "node_modules") walk(`${path}/`);
      } else if (/\.m?js$/.test(path) || path === MANIFEST) files.push(Buffer.from(path));
    }
  };
  walk("");
  const all = createHash("sha256");
  // in the order of the bytes of the paths
  for (const path of files.toSorted((a, b) => a.compare(b)).map(String)) {
    all.update(`${path}\0${createHash("sha256").update(fs.readFileSync(`${dir}/${path}`)).digest("hex")}`);
  }
  return all.digest("hex");
};

/** The bytes the heap and, of these, the array buffers still hold once collected. */
const held = (host: Process): { retained: number; backing: number } => {
  host.getBuiltinModule("node:v8").setFlagsFromString("--expose-gc");
  host.getBuiltinModule("node:vm").runInNewContext("gc()");
  const { heapUsed, arrayBuffers } = host.memoryUsage();
  return { retained: heapUsed + arrayBuffers, backing: arrayBuffers };
};

const write = (host: Process, path: string): void => {
  const { static: areas, buffers, used, blocks, views, leases, copies } = usage;
  try {
    const fs = host.getBuiltinModule("node:fs");
    const main = fs.realpathSync(host.argv[1] ?? ".");
    const log = {
      schema: 1,
      target: "js",
      artifact: identity(host, host.getBuiltinModule("node:path").dirname(main)),
      engine: `node ${host.versions.node}, v8 ${host.versions.v8}, ${host.platform} ${host.arch}`,
      peaks: { static: areas, buffers },
      used,
      made: { blocks, views, leases, copies },
      ...held(host),
    };
    fs.writeFileSync(path, `${JSON.stringify(log)}\n`);
  } catch (error) {
    writeStderr(`error: the memory log was not written: ${error instanceof Error ? error.message : String(error)}\n`);
  }
};

const path = takeEnv("FLICK_MEMORY");
if (path) globalThis.process.once("exit", () => { write(globalThis.process, path); });
