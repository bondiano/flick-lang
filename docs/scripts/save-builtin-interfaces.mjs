// Saves what the browser compiler finds when it checks its built-in modules,
// for its workers to load instead of checking them again.
//
// Usage:
//   node docs/scripts/save-builtin-interfaces.mjs [dir with flick_wasm.js]

import { readFileSync, writeFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

const dir = path.resolve(
  process.argv[2] ?? fileURLToPath(new URL("../src/playground/wasm", import.meta.url)),
);
const compiler = await import(pathToFileURL(path.join(dir, "flick_wasm.js")).href);
compiler.initSync({ module: readFileSync(path.join(dir, "flick_wasm_bg.wasm")) });
writeFileSync(path.join(dir, "builtin-interfaces.json"), compiler.builtin_interfaces());
