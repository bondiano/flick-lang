// Optimize the compiler after linking several Rust crates. Keep every
// import/export and wasm-bindgen's metadata while minimizing instruction size.
import { execFileSync } from "node:child_process";
import { readFileSync, renameSync, rmSync } from "node:fs";

const file = process.argv[2];
if (!file) throw new Error("usage: node tools/wasm-dedup/index.mjs <compiler.wasm>");

const version = execFileSync("wasm-opt", ["--version"], { encoding: "utf8" }).trim();
if (!/^wasm-opt version 133(?:\s|$)/.test(version)) {
  throw new Error(`expected Binaryen 133, got ${version}; nix develop provides the pinned tool`);
}

const shape = (module) => {
  const ordered = (entries) => entries.map((entry) => JSON.stringify(entry)).sort();
  return JSON.stringify({
    imports: ordered(WebAssembly.Module.imports(module)),
    exports: ordered(WebAssembly.Module.exports(module)),
  });
};
const metadata = (module) => JSON.stringify(WebAssembly.Module.customSections(
  module, "__wasm_bindgen_unstable",
).map((section) => Buffer.from(section).toString("hex")));
const before = readFileSync(file);
const original = new WebAssembly.Module(before);
const temporary = `${file}.${process.pid}.dedup`;
try {
  // Merge similar bodies before local optimization obscures their shared structure.
  execFileSync("wasm-opt", [
    file,
    "--duplicate-function-elimination", "--merge-similar-functions", "--converge", "-Oz",
    // Group related Rust functions for gzip only when the linker supplied names.
    ...(WebAssembly.Module.customSections(original, "name").length ? ["--reorder-functions-by-name"] : []),
    "--strip-debug", "--strip-producers",
    "-o", temporary,
  ], { stdio: "inherit" });
  const after = readFileSync(temporary);
  const optimized = new WebAssembly.Module(after);
  if (shape(optimized) !== shape(original)) throw new Error("WASM optimization changed imports or exports");
  if (metadata(optimized) !== metadata(original)) throw new Error("WASM optimization changed wasm-bindgen metadata");
  if (after.length > before.length) throw new Error("WASM optimization increased the artifact size");
  renameSync(temporary, file);
  console.log(`WASM size optimization: ${before.length} → ${after.length} bytes (${version})`);
} finally {
  rmSync(temporary, { force: true });
}
