// Bundle the standalone `packages/ui` sources and its prebuilt zero-WASI
// `flick:plugin@0.7.0` WebAssembly component into `docs/src/playground/wasm/`
// so `compiler.worker.ts` can load `ui` lazily as a normal external package.
//
// Usage:
//   node docs/scripts/bundle-ui-package.mjs [--out docs/src/playground/wasm]

import { createHash } from "node:crypto";
import { copyFileSync, mkdirSync, readdirSync, readFileSync, writeFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const scriptDir = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(scriptDir, "../..");
const uiDir = path.join(repoRoot, "packages/ui");
const uiSrcDir = path.join(uiDir, "src");
const uiManifestPath = path.join(uiDir, "flick.toml");
const uiWasmPath = path.join(uiDir, "plugin/component.wasm");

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

const manifestText = readFileSync(uiManifestPath, "utf8");
const shaMatch = manifestText.match(/^\s*plugin-sha256\s*=\s*"([0-9a-f]{64})"/m);
if (!shaMatch) {
  throw new Error(`missing plugin-sha256 in ${uiManifestPath}`);
}
const expectedSha = shaMatch[1].toLowerCase();
const wasmBytes = readFileSync(uiWasmPath);
const actualSha = createHash("sha256").update(wasmBytes).digest("hex");
if (actualSha !== expectedSha) {
  throw new Error(
    `packages/ui/plugin/component.wasm SHA-256 mismatch: manifest expects ${expectedSha}, file has ${actualSha}`,
  );
}

const entries = [];
walkFl(uiSrcDir, uiSrcDir, entries);
entries.sort(([a], [b]) => a.localeCompare(b));
const sources = Object.fromEntries(entries);

mkdirSync(outDir, { recursive: true });
copyFileSync(uiWasmPath, path.join(outDir, "ui-plugin.wasm"));
writeFileSync(path.join(outDir, "ui-sources.json"), `${JSON.stringify(sources)}\n`, "utf8");
writeFileSync(
  path.join(outDir, "ui-manifest.json"),
  `${JSON.stringify({ package: "ui", sha256: actualSha })}\n`,
  "utf8",
);
