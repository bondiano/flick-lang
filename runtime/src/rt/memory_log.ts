// The memory log: with FLICK_MEMORY set to a file, a program on Node writes
// there, when its main has ended, what the runtime counted (core/usage.ts) and
// what the engine still holds, as one JSON object that
// `flick build --memory-report` reads. The runners load this module only then.
import { usage } from "../core/usage.ts";
import { writeStderr } from "./cause.ts";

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

export const writeMemoryLog = (path: string): void => {
  const host = globalThis.process;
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
