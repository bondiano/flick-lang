#!/usr/bin/env node
// Builds deterministic, freestanding `wasm32-unknown-unknown` C99 runtime static
// archives (`libflick_rt_managed.a`, `libflick_rt_cps.a`, `libflick_rt_cabi.a`)
// using the host's pinned `clang --target=wasm32-unknown-unknown -ffreestanding`
// and `llvm-ar rcsD` so browser WebAssembly builds never need Clang (#2536).
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { brotliCompress, brotliCompressSync, constants as zlibConstants, gzip, gzipSync } from "node:zlib";
import { promisify } from "node:util";

const gzipAsync = promisify(gzip);
const brotliCompressAsync = promisify(brotliCompress);

const here = dirname(fileURLToPath(import.meta.url));
export const REPO_ROOT = resolve(here, "../..");
export const RUNTIME_ROOT = join(REPO_ROOT, "backends/native/runtime");
export const RUNTIME_INCLUDE_DIR = join(RUNTIME_ROOT, "include");
export const RUNTIME_SRC_DIR = join(RUNTIME_ROOT, "src");

export const RUNTIME_ARCHIVE_SPECS = [
  {
    toolId: "rt-managed",
    filename: "libflick_rt_managed.a",
    description:
      "Freestanding wasm32 Perceus RC allocator, ADTs, closures, UTF-16 strings, portable numerics, and ABI boundary (0 WASI/libc imports)",
    sources: ["rc.c", "string_utf16.c", "numeric.c", "boundary.c"],
    dependsOn: [],
    license: "MIT",
  },
  {
    toolId: "rt-cps",
    filename: "libflick_rt_cps.a",
    description:
      "Freestanding wasm32 selective-CPS one-shot continuation frames, bounded pool, and trampoline driver",
    sources: ["cps_frame.c"],
    dependsOn: ["rt-managed"],
    license: "MIT",
  },
  {
    toolId: "rt-cabi",
    filename: "libflick_rt_cabi.a",
    description:
      "Freestanding wasm32 Canonical ABI scratch arena, UTF-16/list lift-lower adapters, Perceus counters, and resource handles",
    sources: ["wasm_cabi.c"],
    dependsOn: ["rt-managed"],
    license: "MIT",
  },
];

// External undefined symbols permitted across freestanding wasm32 runtime objects:
// only wasm-ld linker-synthesized symbols and intra-runtime `flick_*` / `cabi_*` calls.
const ALLOWED_UNDEFINED_RE =
  /^(?:__heap_base|__stack_pointer|__indirect_function_table|__linear_memory|__data_end|__global_base|flick_[a-z0-9_]+|cabi_realloc)$/;

export const sha256Hex = (bytes) => createHash("sha256").update(bytes).digest("hex");

export const measureBufferSizes = (bytes) => {
  const buf = Buffer.isBuffer(bytes) ? bytes : Buffer.from(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  const gzip6 = gzipSync(buf, { level: 6 });
  const gzip9 = gzipSync(buf, { level: 9 });
  const brotli = brotliCompressSync(buf, {
    params: {
      [zlibConstants.BROTLI_PARAM_QUALITY]: 11,
      [zlibConstants.BROTLI_PARAM_MODE]: zlibConstants.BROTLI_MODE_GENERIC,
    },
  });
  return {
    rawBytes: buf.byteLength,
    gzip6Bytes: gzip6.byteLength,
    gzipBytes: gzip9.byteLength,
    brotliBytes: brotli.byteLength,
    sha256: sha256Hex(buf),
  };
};

export const measureBufferSizesAsync = async (bytes) => {
  const buf = Buffer.isBuffer(bytes) ? bytes : Buffer.from(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  const [gzip6, gzip9, brotli] = await Promise.all([
    gzipAsync(buf, { level: 6 }),
    gzipAsync(buf, { level: 9 }),
    brotliCompressAsync(buf, {
      params: {
        [zlibConstants.BROTLI_PARAM_QUALITY]: 11,
        [zlibConstants.BROTLI_PARAM_MODE]: zlibConstants.BROTLI_MODE_GENERIC,
      },
    }),
  ]);
  return {
    rawBytes: buf.byteLength,
    gzip6Bytes: gzip6.byteLength,
    gzipBytes: gzip9.byteLength,
    brotliBytes: brotli.byteLength,
    sha256: sha256Hex(buf),
  };
};

const runTool = (cmd, args, env) => {
  const res = spawnSync(cmd, args, { env, encoding: "utf8" });
  if (res.error) throw new Error(`failed to spawn ${cmd}: ${res.error.message}`);
  if (res.status !== 0) {
    throw new Error(`${cmd} ${args.join(" ")} failed (exit ${res.status}):\n${res.stdout}\n${res.stderr}`);
  }
  return res;
};

const parseNmSymbols = (stdout) => {
  const symbols = [];
  for (const rawLine of stdout.split(/\r?\n/)) {
    const line = rawLine.trim();
    if (!line || line.endsWith(":")) continue;
    const parts = line.split(/\s+/);
    const name = parts[parts.length - 1];
    if (name) symbols.push(name);
  }
  return symbols;
};

export const buildRuntimeArchives = (options = {}) => {
  const outDir = resolve(options.outDir ?? join(REPO_ROOT, "target/browser-llvm/runtime"));
  const optLevel = options.optLevel ?? "-Oz";
  const clang = options.clang ?? process.env.CLANG ?? "clang";
  const llvmAr = options.llvmAr ?? process.env.LLVM_AR ?? "llvm-ar";
  const llvmNm = options.llvmNm ?? process.env.LLVM_NM ?? "llvm-nm";

  if (!["-O0", "-O1", "-O2", "-O3", "-Os", "-Oz"].includes(optLevel)) {
    throw new Error(`unsupported optimization level: ${optLevel}`);
  }

  mkdirSync(outDir, { recursive: true });
  const work = mkdtempSync(join(tmpdir(), "flick-browser-rt-"));
  // NixOS clang-wrapper injects _FORTIFY_SOURCE unless NIX_HARDENING_ENABLE is cleared.
  const toolEnv = { ...process.env, NIX_HARDENING_ENABLE: "", ZERO_AR_DATE: "1" };

  try {
    const clangVersion = runTool(clang, ["--version"], toolEnv).stdout.split(/\r?\n/)[0]?.trim() ?? clang;
    const artifacts = [];

    for (const spec of RUNTIME_ARCHIVE_SPECS) {
      const objPaths = [];
      const definedSymbols = new Set();
      const undefinedSymbols = new Set();

      for (const relSrc of spec.sources) {
        const srcPath = join(RUNTIME_SRC_DIR, relSrc);
        const objName = relSrc.replace(/\.c$/, ".o");
        const objPath = join(work, `${spec.toolId}_${objName}`);

        runTool(
          clang,
          [
            "--target=wasm32-unknown-unknown",
            "-std=c99",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wpedantic",
            "-Wno-unused-command-line-argument",
            "-ffreestanding",
            "-fno-builtin",
            "-fno-ident",
            "-ffunction-sections",
            "-fdata-sections",
            `-ffile-prefix-map=${REPO_ROOT}=.`,
            optLevel,
            `-I${RUNTIME_INCLUDE_DIR}`,
            "-c",
            srcPath,
            "-o",
            objPath,
          ],
          toolEnv,
        );

        const undefOut = runTool(llvmNm, ["--undefined-only", objPath], toolEnv).stdout;
        for (const sym of parseNmSymbols(undefOut)) {
          if (!ALLOWED_UNDEFINED_RE.test(sym)) {
            throw new Error(
              `freestanding runtime object ${relSrc} (${spec.filename}) has forbidden external symbol '${sym}'`,
            );
          }
          undefinedSymbols.add(sym);
        }

        const defOut = runTool(llvmNm, ["--defined-only", "--extern-only", objPath], toolEnv).stdout;
        for (const sym of parseNmSymbols(defOut)) {
          definedSymbols.add(sym);
        }

        objPaths.push(objPath);
      }

      const archivePath = join(outDir, spec.filename);
      rmSync(archivePath, { force: true });
      // `rcsD` produces deterministic archives (zero timestamps, uid/gid 0).
      runTool(llvmAr, ["rcsD", archivePath, ...objPaths], toolEnv);

      const bytes = readFileSync(archivePath);
      const metrics = measureBufferSizes(bytes);
      // Remove symbols defined within the same archive from its external requirements.
      const externalRefs = Array.from(undefinedSymbols)
        .filter((sym) => !definedSymbols.has(sym))
        .sort();

      artifacts.push({
        toolId: spec.toolId,
        filename: spec.filename,
        path: archivePath,
        kind: "static-archive",
        target: "wasm32-unknown-unknown",
        optLevel,
        description: spec.description,
        sources: spec.sources.map((s) => `backends/native/runtime/src/${s}`),
        dependsOn: spec.dependsOn,
        license: spec.license,
        definedSymbolCount: definedSymbols.size,
        externalRefs,
        ...metrics,
      });
    }

    const manifest = {
      schemaVersion: 1,
      target: "wasm32-unknown-unknown",
      optLevel,
      compiler: clangVersion,
      archives: artifacts.map(({ path: _path, ...rest }) => rest),
    };
    const manifestPath = join(outDir, "runtime-manifest.json");
    writeFileSync(manifestPath, `${JSON.stringify(manifest, null, 2)}\n`);
    return { outDir, manifestPath, manifest, artifacts };
  } finally {
    rmSync(work, { recursive: true, force: true });
  }
};

const parseArgs = (argv) => {
  const opts = {};
  for (let i = 0; i < argv.length; i += 1) {
    const arg = argv[i];
    if (arg === "--out-dir" && argv[i + 1]) opts.outDir = argv[++i];
    else if (arg === "--opt" && argv[i + 1]) opts.optLevel = argv[++i];
    else if (arg === "--clang" && argv[i + 1]) opts.clang = argv[++i];
    else if (arg === "--ar" && argv[i + 1]) opts.llvmAr = argv[++i];
    else if (arg === "--nm" && argv[i + 1]) opts.llvmNm = argv[++i];
    else if (arg === "--help" || arg === "-h") {
      console.log(
        "Usage: node tools/browser-llvm/build-rt-archives.mjs [--out-dir DIR] [--opt -Oz|-O2] [--clang BIN] [--ar BIN] [--nm BIN]",
      );
      process.exit(0);
    } else {
      throw new Error(`unknown argument: ${arg}`);
    }
  }
  return opts;
};

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const result = buildRuntimeArchives(parseArgs(process.argv.slice(2)));
  for (const a of result.artifacts) {
    console.log(
      `${a.filename}: raw=${a.rawBytes} B, gzip=${a.gzipBytes} B, brotli=${a.brotliBytes} B, sha256=${a.sha256}, defs=${a.definedSymbolCount}, ext=[${a.externalRefs.join(",")}]`,
    );
  }
  console.log(`wrote ${result.manifestPath}`);
}
