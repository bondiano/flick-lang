// Dynamic access to Node.js built-in modules via `process.getBuiltinModule`, so
// browser bundles never see static `node:` imports.

export const nodeProcess = (): NodeJS.Process => {
  const host = typeof process === "undefined" ? undefined : process;
  if (host?.getBuiltinModule === undefined) {
    throw new Error("Node.js built-in modules are available only on Node.js");
  }
  return host;
};

export const nodeFs = () => nodeProcess().getBuiltinModule("node:fs");
export const nodeFsPromises = () => nodeProcess().getBuiltinModule("node:fs/promises");
export const nodePath = () => nodeProcess().getBuiltinModule("node:path");
export const nodeUrl = () => nodeProcess().getBuiltinModule("node:url");
export const nodeOs = () => nodeProcess().getBuiltinModule("node:os");
export const nodeCrypto = () => nodeProcess().getBuiltinModule("node:crypto");
export const nodeChildProcess = () => nodeProcess().getBuiltinModule("node:child_process");
export const nodeReadline = () => nodeProcess().getBuiltinModule("node:readline");
export const nodeStream = () => nodeProcess().getBuiltinModule("node:stream");
export const nodeZlib = () => nodeProcess().getBuiltinModule("node:zlib");
