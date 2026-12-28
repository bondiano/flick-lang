#!/usr/bin/env node
// Emits the pinned `manifest.json` (BrowserLlvmManifest schema v1) with exact
// raw, gzip (level 6 & 9), and Brotli (quality 11) byte sizes, SHA-256 digests,
// and SPDX licenses for the browser LLVM/LLD Wasm distribution and freestanding
// runtime archives (#2536).
import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

import { measureBufferSizes, measureBufferSizesAsync } from "./build-rt-archives.mjs";

const WASM_ARTIFACTS = [
  {
    toolId: "llvm-wasm-driver",
    relPath: "bin/llvm-wasm-driver.wasm",
    kind: "wasm",
    license: "Apache-2.0 WITH LLVM-exception AND MIT",
  },
  {
    toolId: "llvm-opt",
    relPath: "bin/opt.wasm",
    kind: "wasm",
    license: "Apache-2.0 WITH LLVM-exception AND MIT",
  },
  {
    toolId: "llvm-llc",
    relPath: "bin/llc.wasm",
    kind: "wasm",
    license: "Apache-2.0 WITH LLVM-exception AND MIT",
  },
  {
    toolId: "wasm-ld",
    relPath: "bin/wasm-ld.wasm",
    kind: "wasm",
    license: "Apache-2.0 WITH LLVM-exception AND MIT",
  },
];

const RUNTIME_ARTIFACTS = [
  { toolId: "rt-managed", relPath: "runtime/libflick_rt_managed.a", kind: "static-archive", license: "MIT" },
  { toolId: "rt-cps", relPath: "runtime/libflick_rt_cps.a", kind: "static-archive", license: "MIT" },
  { toolId: "rt-cabi", relPath: "runtime/libflick_rt_cabi.a", kind: "static-archive", license: "MIT" },
];

export const buildManifest = ({ distDir, llvmVersion, distribution = "flick-browser-llvm-wasi" }) => {
  const root = resolve(distDir);
  const assets = [];

  for (const spec of [...WASM_ARTIFACTS, ...RUNTIME_ARTIFACTS]) {
    const absPath = join(root, spec.relPath);
    if (!existsSync(absPath)) continue;
    const bytes = readFileSync(absPath);
    const metrics = measureBufferSizes(bytes);
    assets.push({
      toolId: spec.toolId,
      abiVersion: spec.kind === "static-archive" ? "flick-native-abi-v1" : llvmVersion,
      path: spec.relPath,
      kind: spec.kind,
      license: spec.license,
      rawBytes: metrics.rawBytes,
      gzip6Bytes: metrics.gzip6Bytes,
      gzipBytes: metrics.gzipBytes,
      brotliBytes: metrics.brotliBytes,
      maxBytes: metrics.rawBytes,
      sha256: metrics.sha256,
    });
  }

  return {
    schemaVersion: 1,
    distribution,
    llvmVersion,
    target: "wasm32-unknown-unknown",
    assets,
  };
};

export const buildManifestAsync = async ({ distDir, llvmVersion, distribution = "flick-browser-llvm-wasi" }) => {
  const root = resolve(distDir);
  const existing = [...WASM_ARTIFACTS, ...RUNTIME_ARTIFACTS].filter((spec) =>
    existsSync(join(root, spec.relPath)),
  );
  const assets = await Promise.all(
    existing.map(async (spec) => {
      const bytes = readFileSync(join(root, spec.relPath));
      const metrics = await measureBufferSizesAsync(bytes);
      return {
        toolId: spec.toolId,
        abiVersion: spec.kind === "static-archive" ? "flick-native-abi-v1" : llvmVersion,
        path: spec.relPath,
        kind: spec.kind,
        license: spec.license,
        rawBytes: metrics.rawBytes,
        gzip6Bytes: metrics.gzip6Bytes,
        gzipBytes: metrics.gzipBytes,
        brotliBytes: metrics.brotliBytes,
        maxBytes: metrics.rawBytes,
        sha256: metrics.sha256,
      };
    }),
  );
  return {
    schemaVersion: 1,
    distribution,
    llvmVersion,
    target: "wasm32-unknown-unknown",
    assets,
  };
};

const parseArgs = (argv) => {
  const opts = { llvmVersion: "21.1.8" };
  for (let i = 0; i < argv.length; i += 1) {
    const a = argv[i];
    if (a === "--dist-dir" && argv[i + 1]) opts.distDir = argv[++i];
    else if (a === "--llvm-version" && argv[i + 1]) opts.llvmVersion = argv[++i];
    else if (a === "--distribution" && argv[i + 1]) opts.distribution = argv[++i];
    else if (a === "--out" && argv[i + 1]) opts.out = argv[++i];
    else throw new Error(`unknown argument: ${a}`);
  }
  if (!opts.distDir) throw new Error("--dist-dir is required");
  return opts;
};

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const opts = parseArgs(process.argv.slice(2));
  const manifest = await buildManifestAsync(opts);
  const outPath = resolve(opts.out ?? join(opts.distDir, "manifest.json"));
  writeFileSync(outPath, `${JSON.stringify(manifest, null, 2)}\n`);
  for (const a of manifest.assets) {
    console.log(
      `${a.toolId} (${a.path}): raw=${a.rawBytes} B, gzip=${a.gzipBytes} B, brotli=${a.brotliBytes} B, sha256=${a.sha256}`,
    );
  }
  console.log(`wrote ${outPath}`);
}
