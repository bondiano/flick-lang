// Bundle the packages with a compiler plugin that the playground loads
// lazily, as normal external packages: the sources of each and its prebuilt
// zero-WASI WebAssembly component, into `docs/src/playground/wasm/`.
//
// Usage:
//   node docs/scripts/bundle-packages.mjs [--out docs/src/playground/wasm]

import { createHash } from "node:crypto";
import { copyFileSync, mkdirSync, readdirSync, readFileSync, writeFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const PACKAGES = ["ui", "machine"];

const scriptDir = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(scriptDir, "../..");

const outArgIdx = process.argv.indexOf("--out");
const outDir =
  outArgIdx >= 0 && process.argv[outArgIdx + 1]
    ? path.resolve(process.cwd(), process.argv[outArgIdx + 1])
    : path.join(repoRoot, "docs/src/playground/wasm");

function walkFl(dir, root, entries) {
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    const abs = path.join(dir, entry.name);
    if (entry.isDirectory()) {
      walkFl(abs, root, entries);
    } else if (entry.name.endsWith(".fl")) {
      const rel = path.relative(root, abs).split(path.sep).join("/");
      entries.push([rel, readFileSync(abs, "utf8")]);
    }
  }
}

function bundle(name) {
  const dir = path.join(repoRoot, "packages", name);
  const manifestPath = path.join(dir, "flick.toml");
  const wasmPath = path.join(dir, "plugin/component.wasm");
  const shaMatch = readFileSync(manifestPath, "utf8").match(/^\s*plugin-sha256\s*=\s*"([0-9a-f]{64})"/m);
  if (!shaMatch) {
    throw new Error(`missing plugin-sha256 in ${manifestPath}`);
  }
  const expectedSha = shaMatch[1].toLowerCase();
  const sha256 = createHash("sha256").update(readFileSync(wasmPath)).digest("hex");
  if (sha256 !== expectedSha) {
    throw new Error(`${wasmPath} SHA-256 mismatch: manifest expects ${expectedSha}, file has ${sha256}`);
  }
  const entries = [];
  const src = path.join(dir, "src");
  walkFl(src, src, entries);
  entries.sort(([a], [b]) => a.localeCompare(b));
  copyFileSync(wasmPath, path.join(outDir, `${name}-plugin.wasm`));
  writeFileSync(path.join(outDir, `${name}-sources.json`), `${JSON.stringify(Object.fromEntries(entries))}\n`, "utf8");
  writeFileSync(path.join(outDir, `${name}-manifest.json`), `${JSON.stringify({ package: name, sha256 })}\n`, "utf8");
}

mkdirSync(outDir, { recursive: true });
PACKAGES.forEach(bundle);
