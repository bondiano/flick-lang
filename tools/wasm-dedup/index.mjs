// Optimize the compiler after linking several Rust crates. Keep every
// import/export and wasm-bindgen's metadata while minimizing instruction size.
import { execFileSync } from "node:child_process";
import { readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";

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

// Browser wasm-bindgen bundles never run through wasm-tools componentize, so
// wit-bindgen's `component-type:*` custom sections emitted by shared crates
// are dead weight. Remove them while preserving `__wasm_bindgen_unstable`.
const readLeb = (bytes, offset) => {
  let value = 0;
  let shift = 0;
  while (true) {
    const byte = bytes[offset++];
    value |= (byte & 0x7f) << shift;
    if ((byte & 0x80) === 0) return [value, offset];
    shift += 7;
  }
};
const writeLeb = (value) => {
  const bytes = [];
  do {
    const next = value & 0x7f;
    value >>>= 7;
    bytes.push(next | (value ? 0x80 : 0));
  } while (value);
  return bytes;
};
// Rust v0 symbols (`_R...`) lead with mangled path-depth tags (`_RNvM`, `_RINvX`),
// scattering functions from the same module under plain lexical sort. Rewriting
// the temporary `name` section to `<crate::module::...>|<symbol>` lets
// `--reorder-functions-by-name` group related functions for gzip before
// `--strip-debug` removes the section.
const rustNameSortKey = (name) => {
  if (!name.startsWith("_R")) return name;
  const parts = [...name.matchAll(/(\d+)([A-Za-z_][A-Za-z0-9_]*)/g)]
    .map((m) => m[2])
    .filter((word) => !/^Cs[A-Za-z0-9]+$/.test(word));
  return parts.length ? `${parts.join("::")}|${name}` : name;
};
const normalizeRustFunctionNames = (bytes) => {
  const chunks = [bytes.subarray(0, 8)];
  let pos = 8;
  let changed = false;
  while (pos < bytes.length) {
    const start = pos;
    const id = bytes[pos++];
    const [len, bodyStart] = readLeb(bytes, pos);
    const end = bodyStart + len;
    if (id === 0) {
      const [nameLen, nameStart] = readLeb(bytes, bodyStart);
      const sectionName = bytes.subarray(nameStart, nameStart + nameLen).toString("utf8");
      if (sectionName === "name") {
        let p = nameStart + nameLen;
        const subChunks = [];
        while (p < end) {
          const subStart = p;
          const sub = bytes[p++];
          const [subLen, subBody] = readLeb(bytes, p);
          const subEnd = subBody + subLen;
          if (sub === 1) {
            let [count, fp] = readLeb(bytes, subBody);
            const entries = [Buffer.from(writeLeb(count))];
            for (let i = 0; i < count; i++) {
              const [idx, fp2] = readLeb(bytes, fp);
              const [fnLen, fp3] = readLeb(bytes, fp2);
              const rawName = bytes.subarray(fp3, fp3 + fnLen).toString("utf8");
              const key = rustNameSortKey(rawName);
              if (key !== rawName) changed = true;
              const encoded = Buffer.from(key, "utf8");
              entries.push(Buffer.from(writeLeb(idx)), Buffer.from(writeLeb(encoded.length)), encoded);
              fp = fp3 + fnLen;
            }
            const body = Buffer.concat(entries);
            subChunks.push(Buffer.from([1, ...writeLeb(body.length)]), body);
          } else {
            subChunks.push(bytes.subarray(subStart, subEnd));
          }
          p = subEnd;
        }
        const sectionBody = Buffer.concat([Buffer.from(writeLeb(4)), Buffer.from("name"), ...subChunks]);
        chunks.push(Buffer.from([0, ...writeLeb(sectionBody.length)]), sectionBody);
        pos = end;
        continue;
      }
    }
    chunks.push(bytes.subarray(start, end));
    pos = end;
  }
  return changed ? Buffer.concat(chunks) : bytes;
};
const stripComponentTypeSections = (bytes) => {
  const chunks = [bytes.subarray(0, 8)];
  let pos = 8;
  let changed = false;
  while (pos < bytes.length) {
    const start = pos;
    const id = bytes[pos++];
    const [len, bodyStart] = readLeb(bytes, pos);
    const end = bodyStart + len;
    if (id === 0) {
      const [nameLen, nameStart] = readLeb(bytes, bodyStart);
      const name = bytes.subarray(nameStart, nameStart + nameLen).toString("utf8");
      if (name.startsWith("component-type:wit-bindgen:")) {
        changed = true;
        pos = end;
        continue;
      }
    }
    chunks.push(bytes.subarray(start, end));
    pos = end;
  }
  return changed ? Buffer.concat(chunks) : bytes;
};

const before = readFileSync(file);
const original = new WebAssembly.Module(before);
const renamed = `${file}.${process.pid}.names`;
const temporary = `${file}.${process.pid}.dedup`;
const polished = `${file}.${process.pid}.dedup2`;
try {
  // Merge similar bodies before local optimization obscures their shared structure.
  const hasNames = WebAssembly.Module.customSections(original, "name").length > 0;
  let inputFile = file;
  if (hasNames) {
    const normalized = normalizeRustFunctionNames(before);
    if (normalized !== before) {
      writeFileSync(renamed, normalized);
      inputFile = renamed;
    }
  }
  execFileSync("wasm-opt", [
    inputFile,
    "--duplicate-function-elimination", "--merge-similar-functions", "--converge", "-Oz",
    // Group related Rust functions for gzip only when the linker supplied names.
    ...(hasNames ? ["--reorder-functions-by-name"] : []),
    "--strip-debug", "--strip-producers",
    "-o", temporary,
  ], { stdio: "inherit" });
  // Re-run local coalescing, frequency-based local reordering and -Oz after
  // name-ordered function renumbering to tighten LEB128 and gzip dictionary
  // encodings while preserving the chosen function order.
  if (hasNames) {
    execFileSync("wasm-opt", [
      temporary,
      "--vacuum", "--remove-unused-brs", "--merge-blocks",
      "--coalesce-locals-learning", "--reorder-locals", "-Oz",
      "-o", polished,
    ], { stdio: "inherit" });
  }
  const after = stripComponentTypeSections(readFileSync(hasNames ? polished : temporary));
  const optimized = new WebAssembly.Module(after);
  if (shape(optimized) !== shape(original)) throw new Error("WASM optimization changed imports or exports");
  if (metadata(optimized) !== metadata(original)) throw new Error("WASM optimization changed wasm-bindgen metadata");
  if (after.length > before.length) throw new Error("WASM optimization increased the artifact size");
  writeFileSync(temporary, after);
  renameSync(temporary, file);
  console.log(`WASM size optimization: ${before.length} → ${after.length} bytes (${version})`);
} finally {
  rmSync(renamed, { force: true });
  rmSync(temporary, { force: true });
  rmSync(polished, { force: true });
}
