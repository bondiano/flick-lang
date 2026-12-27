// Unit & integration tests for browser LLVM tooling, deterministic freestanding
// wasm32 C99 runtime archives, manifest validation, WASI Preview 1 VFS security,
// and end-to-end WASI LLVM+LLD compilation when dist artifacts are built (#2536).
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";

import {
  assetKindOf,
  hasArMagic,
  parseBrowserLlvmManifest,
} from "../../docs/src/playground/wasm-export-manifest.ts";
import {
  ERRNO_NOENT,
  ERRNO_NOSPC,
  InMemoryVfs,
  resolveConfinedPath,
} from "../../docs/src/playground/wasm-export-vfs.ts";
import {
  createBrowserWasiLlvmAdapter,
  detectRequiredRuntimeArchives,
} from "../../docs/src/playground/wasm-export.worker.ts";
import {
  REPO_ROOT,
  RUNTIME_ARCHIVE_SPECS,
  buildRuntimeArchives,
} from "./build-rt-archives.mjs";
import { buildManifest } from "./emit-manifest.mjs";
import {
  MALFORMED_IR,
  MANAGED_CLOSURE_IR,
  SCALAR_PROBE_IR,
  runBenchSuite,
} from "./bench.mjs";

const hasHostLlvmWasmTools = () =>
  ["clang", "llvm-ar", "llvm-nm", "opt", "llc", "wasm-ld"].every((cmd) => {
    const r = spawnSync(cmd, ["--version"], { encoding: "utf8" });
    return !r.error && r.status === 0;
  });

test("InMemoryVfs confines paths, enforces byte quotas, and supports POSIX rename/unlink", () => {
  assert.equal(resolveConfinedPath("/work", "/work", "module.ll"), "/work/module.ll");
  assert.equal(resolveConfinedPath("/work", "/work", "sub/../out.wasm"), "/work/out.wasm");
  assert.equal(resolveConfinedPath("/work", "/work", "../etc/passwd"), undefined);
  assert.equal(resolveConfinedPath("/work", "/work", "/etc/passwd"), undefined);
  assert.equal(resolveConfinedPath("/work", "/work", "bad\0name"), undefined);

  const vfs = new InMemoryVfs(["/work", "/tmp"], { "/work/a.txt": "hello" }, 16);
  assert.equal(vfs.totalBytes(), 5);
  const f = vfs.createEmptyFile("/work/b.bin");
  assert.ok(f);
  assert.equal(vfs.writeFileAt(f, 0, new Uint8Array(11)), 0);
  assert.equal(vfs.writeFileAt(f, 11, new Uint8Array(1)), ERRNO_NOSPC);
  assert.equal(vfs.renamePath("/work/b.bin", "/work/c.bin"), 0);
  assert.equal(vfs.readFile("/work/b.bin"), undefined);
  assert.equal(vfs.readFile("/work/c.bin")?.byteLength, 11);
  assert.equal(vfs.unlinkFile("/work/c.bin"), 0);
  assert.equal(vfs.unlinkFile("/work/c.bin"), ERRNO_NOENT);
  assert.equal(vfs.totalBytes(), 5);
});

test("detectRequiredRuntimeArchives picks minimal archive subset per IR", () => {
  assert.deepEqual(detectRequiredRuntimeArchives(SCALAR_PROBE_IR(23)), []);
  assert.deepEqual(detectRequiredRuntimeArchives(MANAGED_CLOSURE_IR), ["rt-managed"]);
  assert.deepEqual(
    detectRequiredRuntimeArchives("declare ptr @flick_cps_frame_alloc(ptr, i32, i32, ptr)\n"),
    ["rt-cps", "rt-managed"],
  );
  assert.deepEqual(
    detectRequiredRuntimeArchives("declare ptr @cabi_realloc(ptr, i32, i32, i32)\n"),
    ["rt-cabi", "rt-managed"],
  );
});

test("parseBrowserLlvmManifest validates schema, digests, URLs, and tool kinds", () => {
  const validSha = "a".repeat(64);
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
          sha256: validSha,
          rawBytes: 12_000_000,
          license: "Apache-2.0 WITH LLVM-exception",
        },
        {
          toolId: "rt-managed",
          abiVersion: "flick-native-abi-v1",
          path: "runtime/libflick_rt_managed.a",
          sha256: validSha,
          rawBytes: 33_132,
          kind: "static-archive",
          license: "MIT",
        },
      ],
    },
    "https://cdn.example.invalid/llvm/manifest.json",
  );
  assert.equal(assets.length, 2);
  assert.equal(assets[0].url, "https://cdn.example.invalid/llvm/bin/llvm-wasm-driver.wasm");
  assert.equal(assetKindOf(assets[0]), "wasm");
  assert.equal(assetKindOf(assets[1]), "static-archive");

  assert.throws(
    () =>
      parseBrowserLlvmManifest({
        schemaVersion: 2,
        target: "wasm32-unknown-unknown",
        assets: [],
      }),
    /schemaVersion/,
  );
  assert.throws(
    () =>
      parseBrowserLlvmManifest({
        schemaVersion: 1,
        target: "wasm32-unknown-unknown",
        assets: [
          {
            toolId: "llvm-wasm-driver",
            abiVersion: "21.1.8",
            path: "javascript:alert(1)",
            sha256: validSha,
            rawBytes: 100,
          },
        ],
      }),
    /unsafe URL scheme/,
  );
  assert.throws(
    () =>
      parseBrowserLlvmManifest({
        schemaVersion: 1,
        target: "wasm32-unknown-unknown",
        assets: [
          {
            toolId: "llvm-wasm-driver",
            abiVersion: "21.1.8",
            path: "bin/driver.wasm",
            sha256: "not-a-sha",
            rawBytes: 100,
          },
        ],
      }),
    /invalid sha256/,
  );
});

test("buildRuntimeArchives produces deterministic 0-import freestanding archives and links managed closure IR", async (t) => {
  if (!hasHostLlvmWasmTools()) {
    t.skip("host clang/llvm-ar/opt/llc/wasm-ld unavailable");
    return;
  }
  const work = mkdtempSync(join(tmpdir(), "flick-2536-rt-test-"));
  try {
    const dirA = join(work, "a");
    const dirB = join(work, "b");
    const runA = buildRuntimeArchives({ outDir: dirA, optLevel: "-Oz" });
    const runB = buildRuntimeArchives({ outDir: dirB, optLevel: "-Oz" });

    assert.equal(runA.artifacts.length, RUNTIME_ARCHIVE_SPECS.length);
    for (let i = 0; i < runA.artifacts.length; i += 1) {
      const a = runA.artifacts[i];
      const b = runB.artifacts[i];
      assert.equal(a.sha256, b.sha256, `${a.filename} must be bit-for-bit reproducible`);
      assert.ok(hasArMagic(new Uint8Array(readFileSync(a.path))), `${a.filename} must start with !<arch>\\n`);
      assert.ok(a.gzipBytes > 0 && a.brotliBytes > 0);
    }

    // Link MANAGED_CLOSURE_IR against libflick_rt_managed.a using host opt+llc+wasm-ld (0 clang at link time!).
    const ll = join(work, "managed.ll");
    const obj = join(work, "managed.o");
    const wasm = join(work, "managed.wasm");
    writeFileSync(ll, MANAGED_CLOSURE_IR);
    for (const [cmd, args] of [
      ["llc", ["-mtriple=wasm32-unknown-unknown", "-filetype=obj", "-O2", ll, "-o", obj]],
      [
        "wasm-ld",
        [
          "--no-entry",
          "--gc-sections",
          "--strip-all",
          "--export=run_managed",
          obj,
          join(dirA, "libflick_rt_managed.a"),
          "-o",
          wasm,
        ],
      ],
    ]) {
      const res = spawnSync(cmd, args, { encoding: "utf8" });
      assert.equal(res.status, 0, `${cmd} failed: ${res.stderr}`);
    }

    const wasmBytes = readFileSync(wasm);
    const mod = new WebAssembly.Module(wasmBytes);
    assert.deepEqual(WebAssembly.Module.imports(mod), [], "linked managed closure must have 0 WASI/libc imports");
    const inst = new WebAssembly.Instance(mod, {});
    assert.equal(inst.exports.run_managed(30, 12), 42090);

    const manifest = buildManifest({ distDir: work, llvmVersion: "21.1.8" });
    assert.equal(manifest.schemaVersion, 1);
  } finally {
    rmSync(work, { recursive: true, force: true });
  }
});

test("browser WASI adapter refuses cleanly when unconfigured", async () => {
  const adapter = createBrowserWasiLlvmAdapter();
  const ac = new AbortController();
  await assert.rejects(
    () => adapter.emitLlvmIr("module Main", "release", new Map(), ac.signal),
    /not configured on this host/,
  );
  await assert.rejects(
    () => adapter.compileAndLink(SCALAR_PROBE_IR(23), ["score"], "release", new Map(), ac.signal),
    /not configured on this host/,
  );
});

test("real built browser LLVM WASI driver compiles scalar, managed closure, and recovers from malformed IR", async (t) => {
  const distDir = join(REPO_ROOT, "target/browser-llvm/dist");
  if (!existsSync(join(distDir, "bin/llvm-wasm-driver.wasm"))) {
    t.skip("target/browser-llvm/dist/bin/llvm-wasm-driver.wasm not built yet");
    return;
  }
  const report = await runBenchSuite({ distDir, iterations: 3 });
  assert.equal(report.verifications.scalar.imports, 0);
  assert.equal(report.verifications.scalar.scoreResult, 15_158);
  assert.equal(report.verifications.managedClosure.imports, 0);
  assert.equal(report.verifications.managedClosure.runManagedResult, 42090);
  assert.equal(report.verifications.managedClosure.liveObjectsAfterCall, 0);
  assert.equal(report.verifications.malformedIrRecovery.errorDetected, true);
  assert.equal(report.verifications.malformedIrRecovery.subsequentBuildSucceeded, true);
  assert.ok(report.memory.maxLinearPages > 0);
  void MALFORMED_IR;
});
