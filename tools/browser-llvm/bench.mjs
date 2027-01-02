#!/usr/bin/env node
// Size/ablation and WASI Preview 1 worker benchmark harness for the browser
// WebAssembly-only LLVM + LLD distribution (#2536).
//
// Measures:
// - Raw, gzip (level 6 & 9), and Brotli (quality 11) byte sizes vs 10-15 MB gzip target
// - Cold (`WebAssembly.compile` + `Instance`) vs cached `WebAssembly.Module` + fresh `Instance`
// - Repeat latency (median/p95/min/max), peak Wasm linear memory capacity
// - Sustained multi-build session stability (scalar + managed + malformed IR + recovery)
// - Single-module `llvm-wasm-driver.wasm` vs modular `llc.wasm` + `wasm-ld.wasm`
import assert from "node:assert/strict";
import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

import {
  WasmExportPipeline,
  runValidatedWasmExport,
  sha256Hex,
} from "../../docs/src/playground/wasm-export-pipeline.ts";
import {
  createBrowserWasiLlvmAdapter,
  runWasiModule,
} from "../../docs/src/playground/wasm-export.worker.ts";
import { REPO_ROOT, measureBufferSizesAsync, sha256Hex as nodeSha256Hex } from "./build-rt-archives.mjs";

const WASM32_DATALAYOUT =
  'e-m:e-p:32:32-p10:8:8-p20:8:8-i64:64-i128:128-n32:64-S128-ni:1:10:20';

// (a) Freestanding scalar workload matching #2530 control_probe:
//     score(1048576, 12345) === 15158, 0 imports, 0 runtime archives.
export const SCALAR_PROBE_IR = (addConst = 23) => `; ModuleID = 'scalar_probe'
target datalayout = "${WASM32_DATALAYOUT}"
target triple = "wasm32-unknown-unknown"

define i32 @score(i32 %n, i32 %seed) {
entry:
  br label %loop.cond
loop.cond:
  %i = phi i32 [ 0, %entry ], [ %i.next, %loop.latch ]
  %x = phi i32 [ %seed, %entry ], [ %x.next, %loop.latch ]
  %cmp = icmp slt i32 %i, %n
  br i1 %cmp, label %loop.body, label %exit
loop.body:
  %mul = mul i32 %x, 173
  %add = add i32 %mul, 13849
  %rem = srem i32 %add, 65521
  %lt = icmp slt i32 %rem, 16384
  %plus = add i32 %rem, ${addConst}
  %minus = sub i32 %rem, 7
  %x.next = select i1 %lt, i32 %plus, i32 %minus
  br label %loop.latch
loop.latch:
  %i.next = add i32 %i, 1
  br label %loop.cond
exit:
  ret i32 %x
}
`;

// (b) Closure + Perceus RC managed workload linked against precompiled
//     freestanding `libflick_rt_managed.a` (0 WASI/libc imports).
//     Allocates a capturing closure (`k -> x -> x + k`), invokes it via
//     `flick_closure_call`, builds a UTF-16 string via `flick_utf16_from_ascii`
//     + `flick_utf16_concat`, releases every managed object, and returns
//     `(closureResult * 100 + strLen) * 10 + liveAfter` (expects 0 live!).
export const MANAGED_CLOSURE_IR = `; ModuleID = 'managed_closure'
target datalayout = "${WASM32_DATALAYOUT}"
target triple = "wasm32-unknown-unknown"

%flick_val = type { i32, i32, i64 }
%flick_error = type { i32, i32, ptr }
%flick_alloc_stats = type { i64, i64, i64, i64, i64, i64, i64, i64, i64 }

declare ptr @flick_closure_new(ptr, i32, i32, ptr)
declare void @flick_closure_call(ptr sret(%flick_val), ptr, ptr byval(%flick_val), ptr)
declare void @flick_rc_release(ptr)
declare ptr @flick_utf16_from_ascii(ptr, i32)
declare ptr @flick_utf16_concat(ptr, ptr)
declare i32 @flick_utf16_len(ptr)
declare void @flick_alloc_stats(ptr sret(%flick_alloc_stats))
declare void @flick_alloc_stats_reset()

@.str.a = private unnamed_addr constant [6 x i8] c"flick\\00"
@.str.b = private unnamed_addr constant [5 x i8] c"wasm\\00"

define internal void @adder_entry(ptr sret(%flick_val) %ret, ptr %self, ptr byval(%flick_val) %arg, ptr %err) {
entry:
  ; On wasm32 ILP32: flick_closure_t.env starts at offset 32 (verified by flick_boundary_layout_32).
  %env.ptr = getelementptr inbounds i8, ptr %self, i32 32
  %cap.val.ptr = getelementptr inbounds %flick_val, ptr %env.ptr, i32 0, i32 2
  %cap.bits = load i64, ptr %cap.val.ptr, align 8
  %cap.i32 = trunc i64 %cap.bits to i32

  %arg.val.ptr = getelementptr inbounds %flick_val, ptr %arg, i32 0, i32 2
  %arg.bits = load i64, ptr %arg.val.ptr, align 8
  %arg.i32 = trunc i64 %arg.bits to i32

  %sum = add i32 %cap.i32, %arg.i32
  %sum.ext = zext i32 %sum to i64

  %r.kind = getelementptr inbounds %flick_val, ptr %ret, i32 0, i32 0
  store i32 2, ptr %r.kind, align 4
  %r.res = getelementptr inbounds %flick_val, ptr %ret, i32 0, i32 1
  store i32 0, ptr %r.res, align 4
  %r.as = getelementptr inbounds %flick_val, ptr %ret, i32 0, i32 2
  store i64 %sum.ext, ptr %r.as, align 8
  ret void
}

define i32 @run_managed(i32 %k, i32 %x) {
entry:
  call void @flick_alloc_stats_reset()

  %cap = alloca %flick_val, align 8
  %cap.k = getelementptr inbounds %flick_val, ptr %cap, i32 0, i32 0
  store i32 2, ptr %cap.k, align 4
  %cap.r = getelementptr inbounds %flick_val, ptr %cap, i32 0, i32 1
  store i32 0, ptr %cap.r, align 4
  %cap.a = getelementptr inbounds %flick_val, ptr %cap, i32 0, i32 2
  %k.ext = zext i32 %k to i64
  store i64 %k.ext, ptr %cap.a, align 8

  %cl = call ptr @flick_closure_new(ptr @adder_entry, i32 1, i32 1, ptr %cap)

  %arg = alloca %flick_val, align 8
  %arg.k = getelementptr inbounds %flick_val, ptr %arg, i32 0, i32 0
  store i32 2, ptr %arg.k, align 4
  %arg.r = getelementptr inbounds %flick_val, ptr %arg, i32 0, i32 1
  store i32 0, ptr %arg.r, align 4
  %arg.a = getelementptr inbounds %flick_val, ptr %arg, i32 0, i32 2
  %x.ext = zext i32 %x to i64
  store i64 %x.ext, ptr %arg.a, align 8

  %out = alloca %flick_val, align 8
  %err = alloca %flick_error, align 4
  call void @flick_closure_call(ptr sret(%flick_val) %out, ptr %cl, ptr byval(%flick_val) %arg, ptr %err)
  %out.a = getelementptr inbounds %flick_val, ptr %out, i32 0, i32 2
  %out.bits = load i64, ptr %out.a, align 8
  %cl.res = trunc i64 %out.bits to i32

  call void @flick_rc_release(ptr %cl)

  %s1 = call ptr @flick_utf16_from_ascii(ptr @.str.a, i32 5)
  %s2 = call ptr @flick_utf16_from_ascii(ptr @.str.b, i32 4)
  %s3 = call ptr @flick_utf16_concat(ptr %s1, ptr %s2)
  %slen = call i32 @flick_utf16_len(ptr %s3)
  call void @flick_rc_release(ptr %s1)
  call void @flick_rc_release(ptr %s2)
  call void @flick_rc_release(ptr %s3)

  %stats = alloca %flick_alloc_stats, align 8
  call void @flick_alloc_stats(ptr sret(%flick_alloc_stats) %stats)
  %live.ptr = getelementptr inbounds %flick_alloc_stats, ptr %stats, i32 0, i32 2
  %live64 = load i64, ptr %live.ptr, align 8
  %live = trunc i64 %live64 to i32

  %t1 = mul i32 %cl.res, 100
  %t2 = add i32 %t1, %slen
  %t3 = mul i32 %t2, 10
  %final = add i32 %t3, %live
  ret i32 %final
}
`;

// (c) Deliberately malformed LLVM IR (type mismatch: `ret i64` in `i32` function).
export const MALFORMED_IR = `; ModuleID = 'broken'
target datalayout = "${WASM32_DATALAYOUT}"
target triple = "wasm32-unknown-unknown"

define i32 @bad(i32 %x) {
entry:
  %y = add i32 %x, 1
  ret i64 %y
}
`;

const statsOf = (samples) => {
  const sorted = [...samples].sort((a, b) => a - b);
  const n = sorted.length;
  const pick = (p) => sorted[Math.min(n - 1, Math.floor(p * (n - 1)))] ?? 0;
  const sum = sorted.reduce((acc, v) => acc + v, 0);
  return {
    samples: n,
    minMs: Number(sorted[0].toFixed(2)),
    medianMs: Number(pick(0.5).toFixed(2)),
    p95Ms: Number(pick(0.95).toFixed(2)),
    maxMs: Number(sorted[n - 1].toFixed(2)),
    meanMs: Number((sum / n).toFixed(2)),
  };
};

const runSingleDriverOnce = async (mod, ir, exportsList, archivesMap, profile = "release") => {
  const files = new Map([["/work/module.ll", new TextEncoder().encode(ir)]]);
  const argv = [
    "llvm-wasm-driver",
    "compile-link",
    "--input=/work/module.ll",
    "--output=/work/module.wasm",
    `--profile=${profile}`,
    ...exportsList.map((e) => `--export=${e}`),
  ];
  for (const [path, bytes] of archivesMap.entries()) {
    files.set(path, bytes);
    argv.push(`--archive=${path}`);
  }
  return runWasiModule(mod, { argv, initialFiles: files });
};

export const runBenchSuite = async (options = {}) => {
  const distDir = resolve(options.distDir ?? join(REPO_ROOT, "target/browser-llvm/dist"));
  const iterations = options.iterations ?? 20;
  const driverPath = join(distDir, "bin/llvm-wasm-driver.wasm");
  const llcPath = join(distDir, "bin/llc.wasm");
  const lldPath = join(distDir, "bin/wasm-ld.wasm");
  const optPath = join(distDir, "bin/opt.wasm");
  const rtManagedPath = join(distDir, "runtime/libflick_rt_managed.a");
  const rtCpsPath = join(distDir, "runtime/libflick_rt_cps.a");
  const rtCabiPath = join(distDir, "runtime/libflick_rt_cabi.a");

  if (!existsSync(driverPath)) {
    throw new Error(`Missing built browser LLVM driver at ${driverPath}; run build.mjs first`);
  }

  const driverBytes = readFileSync(driverPath);
  const rtManagedBytes = readFileSync(rtManagedPath);
  const manifestPath = join(distDir, "manifest.json");
  const manifestByPath = new Map();
  if (existsSync(manifestPath)) {
    const parsed = JSON.parse(readFileSync(manifestPath, "utf8"));
    for (const a of parsed.assets ?? []) manifestByPath.set(a.path, a);
  }
  const sizeInventory = {};
  const inventorySpecs = [
    ["llvm-wasm-driver.wasm", "bin/llvm-wasm-driver.wasm", driverPath],
    ["llc.wasm", "bin/llc.wasm", llcPath],
    ["wasm-ld.wasm", "bin/wasm-ld.wasm", lldPath],
    ["opt.wasm", "bin/opt.wasm", optPath],
    ["libflick_rt_managed.a", "runtime/libflick_rt_managed.a", rtManagedPath],
    ["libflick_rt_cps.a", "runtime/libflick_rt_cps.a", rtCpsPath],
    ["libflick_rt_cabi.a", "runtime/libflick_rt_cabi.a", rtCabiPath],
  ].filter(([, , p]) => existsSync(p));
  await Promise.all(
    inventorySpecs.map(async ([label, relPath, p]) => {
      const bytes = readFileSync(p);
      const cached = manifestByPath.get(relPath);
      if (cached && cached.rawBytes === bytes.byteLength && cached.sha256 === nodeSha256Hex(bytes)) {
        sizeInventory[label] = {
          rawBytes: cached.rawBytes,
          gzip6Bytes: cached.gzip6Bytes,
          gzipBytes: cached.gzipBytes,
          brotliBytes: cached.brotliBytes,
          sha256: cached.sha256,
        };
      } else {
        sizeInventory[label] = await measureBufferSizesAsync(bytes);
      }
    }),
  );

  // 1. Cold WebAssembly.compile + fresh instance (3 samples).
  const coldCompileSamples = [];
  const coldTotalSamples = [];
  let cachedDriverMod;
  for (let i = 0; i < 3; i += 1) {
    const t0 = performance.now();
    const freshMod = await WebAssembly.compile(driverBytes);
    const compileMs = performance.now() - t0;
    const runRes = await runSingleDriverOnce(freshMod, SCALAR_PROBE_IR(23), ["score"], new Map(), "release");
    assert.equal(runRes.exitCode, 0, runRes.stderr);
    const totalMs = performance.now() - t0;
    coldCompileSamples.push(compileMs);
    coldTotalSamples.push(totalMs);
    cachedDriverMod = freshMod;
  }

  // 2. End-to-end verification via WasmExportPipeline + createBrowserWasiLlvmAdapter:
  //    (a) scalar 0-import, (b) managed closure linked with libflick_rt_managed.a, (c) malformed IR + recovery.
  const driverSha = await sha256Hex(new Uint8Array(driverBytes));
  const rtSha = await sha256Hex(new Uint8Array(rtManagedBytes));
  const assetBytesByUrl = new Map([
    ["https://local.test/llvm-wasm-driver.wasm", new Uint8Array(driverBytes)],
    ["https://local.test/libflick_rt_managed.a", new Uint8Array(rtManagedBytes)],
  ]);

  const irBySource = new Map([
    ["scalar-23", { llvmIr: SCALAR_PROBE_IR(23), exports: ["score"] }],
    ["scalar-29", { llvmIr: SCALAR_PROBE_IR(29), exports: ["score"] }],
    ["managed-closure", { llvmIr: MANAGED_CLOSURE_IR, exports: ["run_managed"] }],
    ["malformed", { llvmIr: MALFORMED_IR, exports: ["bad"] }],
  ]);

  const pipeline = new WasmExportPipeline({
    assets: [
      {
        toolId: "llvm-wasm-driver",
        abiVersion: "21.1.8",
        url: "https://local.test/llvm-wasm-driver.wasm",
        sha256: driverSha,
        maxBytes: driverBytes.byteLength,
      },
      {
        toolId: "rt-managed",
        abiVersion: "flick-native-abi-v1",
        url: "https://local.test/libflick_rt_managed.a",
        sha256: rtSha,
        maxBytes: rtManagedBytes.byteLength,
        kind: "static-archive",
      },
    ],
    fetcher: async (url) => {
      const b = assetBytesByUrl.get(url);
      return b ? { ok: true, status: 200, bytes: b } : { ok: false, status: 404, bytes: new Uint8Array(0) };
    },
    adapter: createBrowserWasiLlvmAdapter({
      emitLlvmIr: async (source) => {
        const entry = irBySource.get(source);
        if (!entry) throw new Error(`unknown test fixture: ${source}`);
        return { ...entry, frontendMs: 0.1 };
      },
    }),
  });

  // (a) Freestanding scalar (0 imports).
  const scalarOut = await pipeline.build("scalar-23", "release", 1);
  assert.equal(scalarOut.status, "ready", scalarOut.error);
  assert.deepEqual(scalarOut.imports, []);
  const scalarExec = await runValidatedWasmExport(scalarOut.wasmBytes, "score", [1_048_576, 12_345]);
  assert.equal(scalarExec.value, 15_158);

  // (b) Managed closure + UTF-16 linked against precompiled libflick_rt_managed.a (0 imports, 0 live).
  const managedOut = await pipeline.build("managed-closure", "release", 2);
  assert.equal(managedOut.status, "ready", managedOut.error);
  assert.deepEqual(managedOut.imports, []);
  const managedExec = await runValidatedWasmExport(managedOut.wasmBytes, "run_managed", [30, 12]);
  // (30+12)*100 + 9 ("flickwasm".length) = 4209; *10 + 0 live = 42090!
  assert.equal(managedExec.value, 42090);

  // (c) Deliberately malformed LLVM IR -> error diagnostic, then immediate clean recovery!
  const badOut = await pipeline.build("malformed", "release", 3);
  assert.equal(badOut.status, "error");
  assert.match(badOut.error, /type|return|does not match|verification failed/i);

  const recoveryOut = await pipeline.build("scalar-29", "release", 4);
  assert.equal(recoveryOut.status, "ready", recoveryOut.error);
  const recoveryExec = await runValidatedWasmExport(recoveryOut.wasmBytes, "score", [1_048_576, 12_345]);
  assert.notEqual(recoveryExec.value, 15_158);

  // 3. Cached WebAssembly.Module + fresh per-job Instance latency & sustained multi-build session stability.
  const warmScalarInst = [];
  const warmScalarRun = [];
  const warmManagedRun = [];
  const memPeakBytes = [];
  const rssStartBytes = process.memoryUsage().rss;

  for (let i = 0; i < iterations; i += 1) {
    const sRes = await runSingleDriverOnce(cachedDriverMod, SCALAR_PROBE_IR(23 + (i % 5)), ["score"], new Map(), "release");
    assert.equal(sRes.exitCode, 0, sRes.stderr);
    warmScalarInst.push(sRes.instantiateMs);
    warmScalarRun.push(sRes.runMs);
    memPeakBytes.push(sRes.memoryBytes);

    if (i % 4 === 0) {
      const mRes = await runSingleDriverOnce(
        cachedDriverMod,
        MANAGED_CLOSURE_IR,
        ["run_managed"],
        new Map([["/work/libflick_rt_managed.a", rtManagedBytes]]),
        "release",
      );
      assert.equal(mRes.exitCode, 0, mRes.stderr);
      warmManagedRun.push(mRes.runMs);
      memPeakBytes.push(mRes.memoryBytes);
    }
    if (i % 5 === 4) {
      const bRes = await runSingleDriverOnce(cachedDriverMod, MALFORMED_IR, ["bad"], new Map(), "release");
      assert.notEqual(bRes.exitCode, 0);
    }
  }
  const rssEndBytes = process.memoryUsage().rss;

  // 4. Optional modular llc.wasm + wasm-ld.wasm latency comparison.
  let modularComparison = null;
  if (existsSync(llcPath) && existsSync(lldPath)) {
    const llcMod = await WebAssembly.compile(readFileSync(llcPath));
    const lldMod = await WebAssembly.compile(readFileSync(lldPath));
    const modSamples = [];
    let llcMem = 0;
    let lldMem = 0;
    for (let i = 0; i < 5; i += 1) {
      const t0 = performance.now();
      const llcRes = await runWasiModule(llcMod, {
        argv: ["llc", "-mtriple=wasm32-unknown-unknown", "-filetype=obj", "-O2", "/work/module.ll", "-o", "/work/module.o"],
        initialFiles: { "/work/module.ll": SCALAR_PROBE_IR(23) },
      });
      assert.equal(llcRes.exitCode, 0, llcRes.stderr);
      const lldRes = await runWasiModule(lldMod, {
        argv: ["wasm-ld", "--no-entry", "--gc-sections", "--strip-all", "--export=score", "/work/module.o", "-o", "/work/module.wasm"],
        initialFiles: llcRes.files,
      });
      assert.equal(lldRes.exitCode, 0, lldRes.stderr);
      modSamples.push(performance.now() - t0);
      llcMem = Math.max(llcMem, llcRes.memoryBytes);
      lldMem = Math.max(lldMem, lldRes.memoryBytes);
    }
    modularComparison = {
      scalarReleaseMs: statsOf(modSamples),
      llcPeakMemoryBytes: llcMem,
      lldPeakMemoryBytes: lldMem,
    };
  }

  pipeline.dispose();

  return {
    nodeVersion: process.version,
    platform: `${process.platform}-${process.arch}`,
    iterations,
    sizes: sizeInventory,
    verifications: {
      scalar: {
        wasmBytes: scalarOut.wasmBytes.byteLength,
        imports: scalarOut.imports.length,
        exports: scalarOut.exports,
        scoreResult: scalarExec.value,
      },
      managedClosure: {
        wasmBytes: managedOut.wasmBytes.byteLength,
        imports: managedOut.imports.length,
        exports: managedOut.exports,
        runManagedResult: managedExec.value,
        liveObjectsAfterCall: managedExec.value % 10,
      },
      malformedIrRecovery: {
        errorDetected: true,
        errorSnippet: badOut.error.slice(0, 160),
        subsequentBuildSucceeded: recoveryOut.status === "ready",
        subsequentScoreResult: recoveryExec.value,
      },
    },
    timings: {
      coldCompileMs: statsOf(coldCompileSamples),
      coldCompilePlusBuildMs: statsOf(coldTotalSamples),
      warmFreshInstanceMs: statsOf(warmScalarInst),
      warmScalarBuildMs: statsOf(warmScalarRun),
      warmManagedBuildMs: statsOf(warmManagedRun),
    },
    memory: {
      minLinearBytes: Math.min(...memPeakBytes),
      maxLinearBytes: Math.max(...memPeakBytes),
      maxLinearPages: Math.max(...memPeakBytes) / 65536,
      rssStartBytes,
      rssEndBytes,
      rssDeltaBytes: rssEndBytes - rssStartBytes,
    },
    modularComparison,
  };
};

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const args = process.argv.slice(2);
  let distDir;
  let outPath;
  let iterations = 20;
  for (let i = 0; i < args.length; i += 1) {
    if (args[i] === "--dist-dir" && args[i + 1]) distDir = args[++i];
    else if (args[i] === "--out" && args[i + 1]) outPath = args[++i];
    else if (args[i] === "--iterations" && args[i + 1]) iterations = Number(args[++i]);
  }
  const report = await runBenchSuite({ distDir, iterations });
  const json = `${JSON.stringify(report, null, 2)}\n`;
  if (outPath) {
    writeFileSync(resolve(outPath), json);
    console.log(`wrote ${outPath}`);
  }
  console.log(json);
}
