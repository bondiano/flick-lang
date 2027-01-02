// End-to-end verification of the isolated browser Wasm export pipeline (#2538):
// - Zero LLVM fetches until explicit Build Wasm
// - Real `#2530` control_probe compilation -> score(1048576, 12345) === 15158
// - Handler constant edit changes resulting Wasm output
// - Offline cached export (0 network bytes, fromCache === true)
// - Corrupted asset SHA-256 rejection & clean recovery
// - Cancellation, stale-edit rejection, timeout, disposal, and next valid edit
// - Separate download vs explicit execution policy
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";

import {
  WasmExportPipeline,
  parseBrowserLlvmManifest,
  runValidatedWasmExport,
  sha256Hex,
  type CacheBacking,
  type PinnedToolAsset,
  type WasmToolAdapter,
} from "../src/playground/wasm-export-pipeline.ts";
import {
  createBrowserWasiLlvmAdapter,
  detectRequiredRuntimeArchives,
} from "../src/playground/wasm-export.worker.ts";

const repoRoot = resolve(dirname(fileURLToPath(import.meta.url)), "../..");
const flickBin = join(repoRoot, "target/debug/flick");

// Minimal valid empty WebAssembly module (8 bytes) for deterministic pinned tool asset tests.
const MINIMAL_WASM = new Uint8Array([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]);

const PROBE_SOURCE = (addConst: number): string => `module Main exposing (score)

effect Policy =
  control adjust : Int -> Int

@export "score"
score : Int -> Int -> Int
let score n seed =
  try
    let mut i = 0
    let mut x = seed
    while i < n do
      x = Policy.adjust ((x * 173 + 13849) % 65521)
      i = i + 1
    x
  with
  | Policy.adjust x -> resume (if x < 16384 then x + ${addConst} else x - 7)
`;

const createMemoryCache = (): CacheBacking & { readonly entries: Map<string, Uint8Array> } => {
  const entries = new Map<string, Uint8Array>();
  return {
    entries,
    async match(key: string) {
      return entries.get(key);
    },
    async put(key: string, bytes: Uint8Array) {
      entries.set(key, bytes.slice());
    },
  };
};

const hasLocalLlvmAndFlick = (): boolean => {
  for (const cmd of [flickBin, "opt", "llc", "wasm-ld"]) {
    const res = spawnSync(cmd, ["--version"], { encoding: "utf8" });
    if (res.error || res.status !== 0) return false;
  }
  return true;
};

/** Real local LLVM adapter compiling Flick source -> LLVM IR -> wasm32 `.wasm` with zero network I/O. */
const realLocalLlvmAdapter = (): WasmToolAdapter => ({
  async emitLlvmIr(source, profile, _modules, signal) {
    if (signal.aborted) throw new Error("Build Wasm cancelled");
    const t0 = performance.now();
    const dir = mkdtempSync(join(tmpdir(), "flick-2538-ir-"));
    try {
      const srcPath = join(dir, "Main.fl");
      const outDir = join(dir, "dist");
      writeFileSync(srcPath, source);
      const res = spawnSync(
        flickBin,
        [
          "--offline",
          "build",
          srcPath,
          "--target",
          "native",
          "--triple",
          "wasm32-unknown-unknown",
          "--profile",
          profile,
          "--ir-only",
          "--out-dir",
          outDir,
        ],
        {
          cwd: repoRoot,
          env: { ...process.env, FLICK_STD_PATH: join(repoRoot, "packages/std") },
          encoding: "utf8",
        },
      );
      if (res.status !== 0) {
        throw new Error(`frontend/native ir-only failed: ${res.stderr || res.stdout}`);
      }
      const llvmIr = readFileSync(join(outDir, "module.ll"), "utf8");
      const exportsDoc = JSON.parse(readFileSync(join(outDir, "exports.json"), "utf8")) as {
        readonly exports: ReadonlyArray<{ readonly export_name: string }>;
      };
      return {
        llvmIr,
        exports: exportsDoc.exports.map((e) => e.export_name),
        frontendMs: performance.now() - t0,
      };
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  },

  async compileAndLink(llvmIr, exports, profile, _modules, signal) {
    if (signal.aborted) throw new Error("Build Wasm cancelled");
    const dir = mkdtempSync(join(tmpdir(), "flick-2538-link-"));
    try {
      const ll = join(dir, "module.ll");
      const bc = join(dir, "module.bc");
      const obj = join(dir, "module.o");
      const wasm = join(dir, "module.wasm");
      writeFileSync(ll, llvmIr);

      const tCodegen = performance.now();
      const passes = profile === "release" ? "-passes=verify,default<O2>" : "-passes=verify";
      const optFlag = profile === "release" ? "-O2" : "-O0";
      for (const [cmd, args] of [
        ["opt", [passes, ll, "-o", bc]],
        ["llc", ["-mtriple=wasm32-unknown-unknown", "-filetype=obj", optFlag, bc, "-o", obj]],
      ] as const) {
        const res = spawnSync(cmd, [...args], { encoding: "utf8" });
        if (res.status !== 0) throw new Error(`${cmd} failed: ${res.stderr}`);
      }
      const codegenMs = performance.now() - tCodegen;

      const tLink = performance.now();
      const ldArgs = ["--no-entry", ...exports.map((e) => `--export=${e}`), "--strip-all", obj, "-o", wasm];
      const ldRes = spawnSync("wasm-ld", ldArgs, { encoding: "utf8" });
      if (ldRes.status !== 0) throw new Error(`wasm-ld failed: ${ldRes.stderr}`);
      const linkMs = performance.now() - tLink;

      return { wasmBytes: new Uint8Array(readFileSync(wasm)), codegenMs, linkMs };
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  },
});

const makePinnedAssets = async (): Promise<ReadonlyArray<PinnedToolAsset>> => {
  const digest = await sha256Hex(MINIMAL_WASM);
  return [
    {
      toolId: "native-backend",
      abiVersion: "0.1.0",
      url: "https://assets.local/native-backend.wasm",
      sha256: digest,
      maxBytes: 1024 * 1024,
    },
    {
      toolId: "llvm-opt",
      abiVersion: "21.1.8",
      url: "https://assets.local/llvm-opt.wasm",
      sha256: digest,
      maxBytes: 1024 * 1024,
    },
  ];
};

test("lazy loading: zero tool fetches until explicit Build Wasm, then cached offline reuse", async () => {
  const assets = await makePinnedAssets();
  const cache = createMemoryCache();
  let fetchCount = 0;
  let offline = false;

  const adapter: WasmToolAdapter = {
    async emitLlvmIr(_source, _profile) {
      return { llvmIr: "define i32 @f() { ret i32 42 }", exports: ["f"], frontendMs: 1.5 };
    },
    async compileAndLink() {
      return { wasmBytes: MINIMAL_WASM, codegenMs: 2.0, linkMs: 0.5 };
    },
  };

  const pipeline = new WasmExportPipeline({
    assets,
    adapter,
    persistentCache: cache,
    fetcher: async () => {
      if (offline) throw new Error("network disabled in offline mode");
      fetchCount += 1;
      return { ok: true, status: 200, bytes: MINIMAL_WASM };
    },
  });

  // Constructing pipeline fetches nothing (mirrors page load / completion / JS emit / VM REPL).
  assert.equal(fetchCount, 0);
  assert.equal(pipeline.cachedToolKeys().length, 0);

  // Cold Build Wasm fetches pinned assets, verifies SHA-256, and populates cache.
  const cold = await pipeline.build("module Main", "release", 1);
  assert.equal(cold.status, "ready");
  assert.equal(fetchCount, assets.length);
  assert.equal(cold.timings.fromCache, false);
  assert.equal(cold.timings.networkTransferBytes, assets.length * MINIMAL_WASM.byteLength);

  // Warm Build Wasm reuses compiled tool modules with 0 network bytes.
  offline = true;
  const warm = await pipeline.build("module Main", "release", 2);
  assert.equal(warm.status, "ready");
  assert.equal(fetchCount, assets.length);
  assert.equal(warm.timings.fromCache, true);
  assert.equal(warm.timings.networkTransferBytes, 0);

  // Fresh worker instance with network disabled still exports offline from persistent cache.
  const offlinePipeline = new WasmExportPipeline({
    assets,
    adapter,
    persistentCache: cache,
    fetcher: async () => {
      throw new Error("network must not be touched offline");
    },
  });
  const offlineRes = await offlinePipeline.build("module Main", "release", 1);
  assert.equal(offlineRes.status, "ready");
  assert.equal(offlineRes.timings.fromCache, true);
  assert.equal(offlineRes.timings.networkTransferBytes, 0);

  pipeline.dispose();
  offlinePipeline.dispose();
});

test("corrupted asset digest is refused before compilation and never poisons cache", async () => {
  const assets = await makePinnedAssets();
  const cache = createMemoryCache();
  let corrupt = true;

  const pipeline = new WasmExportPipeline({
    assets,
    persistentCache: cache,
    adapter: {
      async emitLlvmIr() {
        return { llvmIr: "", exports: [], frontendMs: 1 };
      },
      async compileAndLink() {
        return { wasmBytes: MINIMAL_WASM, codegenMs: 1, linkMs: 1 };
      },
    },
    fetcher: async () => {
      const bytes = MINIMAL_WASM.slice();
      if (corrupt) bytes[bytes.length - 1] ^= 0xff;
      return { ok: true, status: 200, bytes };
    },
  });

  const failed = await pipeline.build("module Main", "release", 1);
  assert.equal(failed.status, "error");
  assert.match(failed.error, /SHA-256 mismatch/);
  assert.equal(cache.entries.size, 0, "corrupted bytes must never enter cache");
  assert.equal(pipeline.cachedToolKeys().length, 0);

  // Recovery: next build with valid bytes succeeds cleanly.
  corrupt = false;
  const recovered = await pipeline.build("module Main", "release", 2);
  assert.equal(recovered.status, "ready");
  assert.equal(cache.entries.size, assets.length);
  pipeline.dispose();
});

test("cancellation, stale-edit rejection, timeout, and next valid edit recovery", async () => {
  const assets = await makePinnedAssets();
  let releaseSlow!: () => void;

  const pipeline = new WasmExportPipeline({
    assets,
    timeoutMs: 150,
    fetcher: async () => ({ ok: true, status: 200, bytes: MINIMAL_WASM }),
    adapter: {
      async emitLlvmIr(source, _profile, _mods, signal) {
        if (source === "SLOW") {
          await new Promise<void>((resolveWait, rejectWait) => {
            releaseSlow = resolveWait;
            signal.addEventListener("abort", () => rejectWait(signal.reason), { once: true });
          });
        }
        return { llvmIr: source, exports: [], frontendMs: 1 };
      },
      async compileAndLink() {
        return { wasmBytes: MINIMAL_WASM, codegenMs: 1, linkMs: 1 };
      },
    },
  });

  // Cancel in-flight build, then verify the next valid edit builds cleanly.
  const cancelledPromise = pipeline.build("SLOW", "release", 1);
  setTimeout(() => pipeline.cancel(1), 15);
  const cancelled = await cancelledPromise;
  assert.equal(cancelled.status, "cancelled");

  // Stale revision (0 < 1) rejected immediately.
  const stale = await pipeline.build("FAST", "release", 0);
  assert.equal(stale.status, "stale");

  // Next valid edit recovers and succeeds.
  const ok = await pipeline.build("FAST", "release", 2);
  assert.equal(ok.status, "ready");

  // Timeout bounds stuck jobs.
  const timedOut = await pipeline.build("SLOW", "release", 3);
  assert.equal(timedOut.status, "error");
  assert.match(timedOut.error, /timed out/);
  void releaseSlow;

  pipeline.dispose();
  const afterDispose = await pipeline.build("FAST", "release", 4);
  assert.equal(afterDispose.status, "error");
  assert.match(afterDispose.error, /disposed/);
});

test("compiles #2530 control_probe locally to Wasm, checks score(1048576, 12345)=15158 and edited output", async (t) => {
  if (!hasLocalLlvmAndFlick()) {
    t.skip("local flick/opt/llc/wasm-ld not available");
    return;
  }
  const assets = await makePinnedAssets();
  const cache = createMemoryCache();
  let outboundCalls = 0;

  const pipeline = new WasmExportPipeline({
    assets,
    persistentCache: cache,
    adapter: realLocalLlvmAdapter(),
    fetcher: async () => {
      outboundCalls += 1;
      return { ok: true, status: 200, bytes: MINIMAL_WASM };
    },
  });

  const cold = await pipeline.build(PROBE_SOURCE(23), "release", 1);
  assert.equal(cold.status, "ready", cold.error);
  assert.ok(cold.wasmBytes && cold.wasmBytes.byteLength > 0);
  assert.deepEqual(cold.imports, [], "control_probe must have 0 imports");
  assert.ok(cold.exports.includes("score"));
  assert.equal(outboundCalls, assets.length, "only pinned tool fetch, zero compilation network requests");

  // Separate explicit execution (never auto-run during build).
  const run1 = await runValidatedWasmExport(cold.wasmBytes, "score", [1_048_576, 12_345]);
  assert.equal(run1.value, 15_158);

  // Edit handler constant (+23 -> +29) and verify changed output with warm cached tools (0 network bytes).
  const warm = await pipeline.build(PROBE_SOURCE(29), "release", 2);
  assert.equal(warm.status, "ready", warm.error);
  assert.ok(warm.wasmBytes);
  assert.equal(warm.timings.fromCache, true);
  assert.equal(warm.timings.networkTransferBytes, 0);
  const run2 = await runValidatedWasmExport(warm.wasmBytes, "score", [1_048_576, 12_345]);
  assert.notEqual(run2.value, 15_158);

  console.log(
    `[2538 control_probe] cold=${JSON.stringify(cold.timings)} warm=${JSON.stringify(warm.timings)} instantiate=${run1.instantiateMs.toFixed(2)}ms score23=${run1.value} score29=${run2.value}`,
  );
  pipeline.dispose();
});

test("static-archive assets verify !<arch> magic, SHA-256, and cache alongside Wasm tools (#2536)", async () => {
  const arBytes = new TextEncoder().encode("!<arch>\n/               0           0     0     0       4         `\n\0\0\0\0");
  const wasmSha = await sha256Hex(MINIMAL_WASM);
  const arSha = await sha256Hex(arBytes);
  const cache = createMemoryCache();
  let observedArchiveLen = 0;

  const assets = parseBrowserLlvmManifest(
    {
      schemaVersion: 1,
      distribution: "flick-browser-llvm-wasi",
      llvmVersion: "21.1.8",
      target: "wasm32-unknown-unknown",
      assets: [
        {
          toolId: "llvm-wasm-driver",
          abiVersion: "21.1.8",
          path: "bin/llvm-wasm-driver.wasm",
          sha256: wasmSha,
          rawBytes: MINIMAL_WASM.byteLength,
        },
        {
          toolId: "rt-managed",
          abiVersion: "flick-native-abi-v1",
          path: "runtime/libflick_rt_managed.a",
          sha256: arSha,
          rawBytes: arBytes.byteLength,
          kind: "static-archive",
        },
      ],
    },
    "https://assets.local/llvm/manifest.json",
  );

  const pipeline = new WasmExportPipeline({
    assets,
    persistentCache: cache,
    fetcher: async (url) => ({
      ok: true,
      status: 200,
      bytes: url.endsWith(".a") ? arBytes : MINIMAL_WASM,
    }),
    adapter: {
      async emitLlvmIr() {
        return { llvmIr: "declare void @flick_rc_release(ptr)", exports: [], frontendMs: 0.2 };
      },
      async compileAndLink(llvmIr, _exports, _profile, modules, _signal, archives) {
        assert.ok(modules.has("llvm-wasm-driver"));
        assert.deepEqual(detectRequiredRuntimeArchives(llvmIr), ["rt-managed"]);
        observedArchiveLen = archives?.get("rt-managed")?.byteLength ?? 0;
        return { wasmBytes: MINIMAL_WASM, codegenMs: 0.5, linkMs: 0.2 };
      },
    },
  });

  const cold = await pipeline.build("module Main", "release", 1);
  assert.equal(cold.status, "ready", cold.error);
  assert.equal(observedArchiveLen, arBytes.byteLength);
  assert.equal(cache.entries.size, 2);

  const warm = await pipeline.build("module Main", "release", 2);
  assert.equal(warm.status, "ready", warm.error);
  assert.equal(warm.timings.fromCache, true);
  assert.equal(warm.timings.networkTransferBytes, 0);
  pipeline.dispose();
});

test("real browser WASI LLVM+LLD adapter compiles scalar, managed closure, and recovers from malformed IR (#2536)", async (t) => {
  const distDir = join(repoRoot, "target/browser-llvm/dist");
  const driverPath = join(distDir, "bin/llvm-wasm-driver.wasm");
  const rtPath = join(distDir, "runtime/libflick_rt_managed.a");
  if (!existsSync(driverPath) || !existsSync(rtPath)) {
    t.skip("browser LLVM WASI dist not built in target/browser-llvm/dist yet");
    return;
  }

  const { SCALAR_PROBE_IR, MANAGED_CLOSURE_IR, MALFORMED_IR } = await import(
    "../../tools/browser-llvm/bench.mjs"
  );
  const driverBytes = new Uint8Array(readFileSync(driverPath));
  const rtBytes = new Uint8Array(readFileSync(rtPath));
  const byUrl = new Map<string, Uint8Array>([
    ["https://local.test/llvm-wasm-driver.wasm", driverBytes],
    ["https://local.test/libflick_rt_managed.a", rtBytes],
  ]);

  const fixtures = new Map<string, { readonly llvmIr: string; readonly exports: ReadonlyArray<string> }>([
    ["scalar", { llvmIr: SCALAR_PROBE_IR(23), exports: ["score"] }],
    ["managed", { llvmIr: MANAGED_CLOSURE_IR, exports: ["run_managed"] }],
    ["malformed", { llvmIr: MALFORMED_IR, exports: ["bad"] }],
    ["recover", { llvmIr: SCALAR_PROBE_IR(29), exports: ["score"] }],
  ]);

  const pipeline = new WasmExportPipeline({
    assets: [
      {
        toolId: "llvm-wasm-driver",
        abiVersion: "21.1.8",
        url: "https://local.test/llvm-wasm-driver.wasm",
        sha256: await sha256Hex(driverBytes),
        maxBytes: driverBytes.byteLength,
      },
      {
        toolId: "rt-managed",
        abiVersion: "flick-native-abi-v1",
        url: "https://local.test/libflick_rt_managed.a",
        sha256: await sha256Hex(rtBytes),
        maxBytes: rtBytes.byteLength,
        kind: "static-archive",
      },
    ],
    fetcher: async (url) => {
      const bytes = byUrl.get(url);
      return bytes ? { ok: true, status: 200, bytes } : { ok: false, status: 404, bytes: new Uint8Array(0) };
    },
    adapter: createBrowserWasiLlvmAdapter({
      emitLlvmIr: async (source) => {
        const fx = fixtures.get(source);
        if (!fx) throw new Error(`missing fixture ${source}`);
        return { ...fx, frontendMs: 0.1 };
      },
    }),
  });

  // (a) Freestanding scalar (0 imports).
  const scalar = await pipeline.build("scalar", "release", 1);
  assert.equal(scalar.status, "ready", scalar.error);
  assert.deepEqual(scalar.imports, []);
  const sRun = await runValidatedWasmExport(scalar.wasmBytes!, "score", [1_048_576, 12_345]);
  assert.equal(sRun.value, 15_158);

  // (b) Managed closure linked against precompiled freestanding libflick_rt_managed.a (0 imports, 0 live).
  const managed = await pipeline.build("managed", "release", 2);
  assert.equal(managed.status, "ready", managed.error);
  assert.deepEqual(managed.imports, []);
  const mRun = await runValidatedWasmExport(managed.wasmBytes!, "run_managed", [30, 12]);
  assert.equal(mRun.value, 42090);

  // (c) Deliberately malformed LLVM IR -> error diagnostic + clean subsequent recovery.
  const bad = await pipeline.build("malformed", "release", 3);
  assert.equal(bad.status, "error");
  assert.match(bad.error, /type|return|does not match|verification failed/i);

  const recovered = await pipeline.build("recover", "release", 4);
  assert.equal(recovered.status, "ready", recovered.error);
  const rRun = await runValidatedWasmExport(recovered.wasmBytes!, "score", [1_048_576, 12_345]);
  assert.notEqual(rRun.value, 15_158);
  pipeline.dispose();
});
