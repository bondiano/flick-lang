// Core Wasm (`flick/wasm` wasm/node and `flick/native` wasm32-node) execution and
// Perceus heap-counter measurement lane for the FP benchmark suite (#2548).
import { spawnSync } from "node:child_process";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import path from "node:path";
import { performance } from "node:perf_hooks";

import { verifyWasmChecksum } from "./audit.mjs";
import { summarizeSamples } from "./metrics.mjs";

function firstDiagnosticLine(text) {
  const lines = String(text || "").split("\n").map((l) => l.trim()).filter(Boolean);
  return lines.find((l) => /error\[FLICK-|FLICK-[A-Z]\d+/.test(l)) ?? lines[0] ?? "unknown error";
}

/**
 * Replaces only the CLI `Host.raw_stdout_line` `main` adapter with a pure `main () = ()`
 * while keeping `run_workload` and `@export "bench_checksum"` byte-for-byte identical.
 */
export function stripHostMainForCoreWasm(source) {
  return source
    .replace(/^import Host\n/m, "")
    .replace(/^import Int\n/m, "")
    .replace(/format_summary[\s\S]*$/m, "main : Unit -> Unit\nlet main () = ()\n")
    .replace(/main : Unit ->\{IO\} Unit[\s\S]*$/m, "main : Unit -> Unit\nlet main () = ()\n");
}

/** Builds and measures one core-Wasm export profile (`directWasm` or `llvmWasm32`). */
export function runWasmProfileLane({
  kind,
  workload,
  sourceText,
  flickBin,
  workDir,
  repoRoot,
  runs,
  env,
  hasWasmTools,
}) {
  const expectedGap = workload.expectedWasmGaps?.[kind] ?? null;
  if (workload.expectedWasmChecksum == null) {
    return {
      status: "unsupported",
      mode: "core-wasm-export",
      reason: expectedGap ?? "workload requires host async/stream runtime not available in freestanding core Wasm",
    };
  }
  if (kind === "llvmWasm32" && !hasWasmTools) {
    return { status: "unavailable", mode: "core-wasm-export", reason: "opt/llc/clang/wasm-ld not found on PATH" };
  }

  const entryMatch = sourceText.match(/^module ([^\s]+)/m);
  const entry = entryMatch[1];
  const leaf = entry.split(".").pop();
  const projDir = path.join(workDir, `wasm-proj-${kind}`);
  const distDir = path.join(workDir, `wasm-dist-${kind}`);
  mkdirSync(path.join(projDir, "src/Bench/Fp"), { recursive: true });
  writeFileSync(path.join(projDir, "src/Bench/Fp", `${leaf}.fl`), stripHostMainForCoreWasm(sourceText));

  const stdPath = path.join(repoRoot, "packages/std");
  const toml =
    kind === "directWasm"
      ? `schema-version = 1\n[project]\nkind = "app"\nentry = "${entry}"\nsource-dir = "src"\n[build]\ntarget = "wasm"\nenvironment = "wasm/node"\n[dependencies]\nstd = { path = "${stdPath}" }\n`
      : `schema-version = 1\n[project]\nkind = "app"\nentry = "${entry}"\nsource-dir = "src"\n[build]\ntarget = "native"\nenvironment = "native/wasm32-node"\n[target.native]\nwasm-cabi = true\n[tools]\n"flick/native" = ["opt", "llc", "clang", "wasm-ld", "node"]\n[dependencies]\nstd = { path = "${stdPath}" }\n`;
  writeFileSync(path.join(projDir, "flick.toml"), toml);

  const t0 = performance.now();
  const build = spawnSync(
    flickBin,
    ["--offline", "build", "--project", projDir, "--profile", "release", "--out-dir", distDir],
    { cwd: repoRoot, env, encoding: "utf8", maxBuffer: 32 << 20 },
  );
  const compileWallMs = performance.now() - t0;
  if (build.status !== 0) {
    const reason = firstDiagnosticLine(`${build.stderr}\n${build.stdout}`);
    if (expectedGap) {
      return {
        status: "unsupported",
        mode: "core-wasm-export",
        cliHostIo: "unsupported (FLICK-P012: Host.raw_stdout_line unavailable on core Wasm)",
        compileWallMs,
        reason,
      };
    }
    throw new Error(`${workload.name} [${kind}]: unexpected Wasm build failure:\n${build.stderr || build.stdout}`);
  }

  const wasmPath = path.join(distDir, kind === "directWasm" ? "program.wasm" : "module.wasm");
  const wasmBytes = readFileSync(wasmPath);
  const mod = new WebAssembly.Module(wasmBytes);
  const imports = WebAssembly.Module.imports(mod);

  const samples = [];
  let perceus = null;
  for (let i = -1; i < runs; i++) {
    const inst = new WebAssembly.Instance(mod);
    const ex = inst.exports;
    const fn = ex.bench_checksum ?? ex[`${entry}.bench_checksum`];
    if (typeof fn !== "function") {
      throw new Error(`${workload.name} [${kind}]: missing bench_checksum export`);
    }
    const beforeAllocs = ex.flick_heap_allocations?.() ?? null;
    const start = performance.now();
    const got = fn();
    const elapsedMs = performance.now() - start;
    const heapAfter = ex.flick_heap_live_objects
      ? {
          liveObjects: ex.flick_heap_live_objects(),
          liveBytes: ex.flick_heap_live_bytes(),
          peakLiveBytes: ex.flick_heap_peak_live_bytes(),
          allocations: beforeAllocs !== null ? ex.flick_heap_allocations() - beforeAllocs : ex.flick_heap_allocations(),
          poolReuses: ex.flick_heap_reuses(),
          inPlaceReuses: ex.flick_heap_in_place_reuses(),
        }
      : null;
    verifyWasmChecksum(workload, kind, got, heapAfter);
    if (i >= 0) {
      samples.push(elapsedMs);
      perceus = heapAfter;
    }
  }
  const tails = summarizeSamples(samples);
  return {
    status: "passed",
    mode: "core-wasm-export",
    cliHostIo: "unsupported (FLICK-P012: Host.raw_stdout_line unavailable on core Wasm)",
    imports: imports.length,
    artifactBytes: wasmBytes.length,
    compileWallMs,
    wallMedianMs: tails.medianMs,
    tails,
    perceus,
    allocsPerItem: perceus && workload.inputSize > 0 ? perceus.allocations / workload.inputSize : null,
  };
}
