#!/usr/bin/env node
// Standalone N0 (#489) LLVM execution profile prototype runner.
// Verifies x86_64-unknown-linux-gnu (ELF, LP64, tailcc/musttail + ccc C ABI)
// and wasm32-unknown-unknown (freestanding core Wasm, zero imports, trampoline tail calls)
// at both -O0 and -O2, plus negative verifier rejection and >= 5-run measurements.
//
// Usage:
//   nix develop .#llvm --command node tools/backend-native-n0/run.mjs [--runs 5] [--json-out <file>]
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { spawnSync } from "node:child_process";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, statSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { performance } from "node:perf_hooks";
import { fileURLToPath } from "node:url";

const here = dirname(fileURLToPath(import.meta.url));
const fixturesDir = join(here, "fixtures");

const args = process.argv.slice(2);
let runs = 5;
let jsonOut = null;
for (let i = 0; i < args.length; i++) {
  if (args[i] === "--runs") {
    runs = Number(args[++i]);
    if (!Number.isInteger(runs) || runs < 1) throw new Error("--runs must be a positive integer");
  } else if (args[i] === "--json-out") {
    jsonOut = resolve(args[++i]);
  } else {
    throw new Error(`unknown argument: ${args[i]}`);
  }
}

function runTool(cmd, cmdArgs, opts = {}) {
  const start = performance.now();
  const res = spawnSync(cmd, cmdArgs, {
    encoding: "utf8",
    maxBuffer: 16 << 20,
    ...opts,
  });
  const elapsedMs = performance.now() - start;
  return { ...res, elapsedMs };
}

function mustRun(cmd, cmdArgs, opts = {}) {
  const res = runTool(cmd, cmdArgs, opts);
  if (res.error) throw new Error(`${cmd} failed to start: ${res.error.message}`);
  if (res.status !== 0) {
    throw new Error(`${cmd} ${cmdArgs.join(" ")} exited ${res.status}\nstdout:\n${res.stdout}\nstderr:\n${res.stderr}`);
  }
  return res;
}

function resolveTool(name) {
  const which = spawnSync("which", [name], { encoding: "utf8" });
  if (which.status !== 0) return null;
  const binPath = which.stdout.trim();
  const ver = spawnSync(binPath, ["--version"], { encoding: "utf8" });
  if (ver.status !== 0) return null;
  const sha256 = createHash("sha256").update(readFileSync(binPath)).digest("hex");
  const lines = ver.stdout.split("\n").map((l) => l.trim()).filter(Boolean);
  const versionLine = lines.find((l) => /version|LLD/i.test(l)) ?? lines[0] ?? "";
  return {
    name,
    path: binPath,
    version: versionLine,
    sha256,
  };
}

function median(values) {
  const sorted = [...values].sort((a, b) => a - b);
  const mid = Math.floor(sorted.length / 2);
  return sorted.length % 2 === 0 ? (sorted[mid - 1] + sorted[mid]) / 2 : sorted[mid];
}

function summarize(values) {
  const sorted = [...values].sort((a, b) => a - b);
  return {
    samples: values.map((v) => Number(v.toFixed(3))),
    min: Number(sorted[0].toFixed(3)),
    median: Number(median(sorted).toFixed(3)),
    max: Number(sorted[sorted.length - 1].toFixed(3)),
  };
}

const requiredTools = ["opt", "llc", "clang", "wasm-ld"];
const tools = {};
const missing = [];
for (const name of requiredTools) {
  const found = resolveTool(name);
  if (!found) missing.push(name);
  else tools[name] = found;
}

if (missing.length > 0) {
  console.error(`UNAVAILABLE: missing required LLVM host tools: ${missing.join(", ")}`);
  console.error("Run inside the pinned LLVM shell: nix develop .#llvm --command node tools/backend-native-n0/run.mjs");
  process.exit(2);
}

const nativeFixtures = [
  "numeric.ll",
  "tail_native.ll",
  "rc_arena.ll",
  "closures_adt.ll",
  "strings_utf16.ll",
  "handlers_ffi.ll",
];

const workRoot = mkdtempSync(join(tmpdir(), "flick-llvm-n0-"));

try {
  // 0. Negative verifier check: corrupted IR must fail opt -passes=verify without publishing an artifact.
  const badIr = join(workRoot, "bad.ll");
  const badOut = join(workRoot, "bad.bc");
  writeFileSync(badIr, "define i32 @broken() {\nentry:\n  ret i64 0\n}\n");
  const badRes = runTool(tools.opt.path, ["-passes=verify", badIr, "-o", badOut]);
  assert.notEqual(badRes.status, 0, "opt -passes=verify must reject type-mismatched LLVM IR");
  assert.equal(existsSync(badOut), false, "failed verification must not produce an output file");

  const results = {
    host: {
      platform: process.platform,
      arch: process.arch,
      node: process.version,
    },
    tools,
    runs,
    profiles: {},
  };

  // 1. Native profile: x86_64-unknown-linux-gnu at -O0 and -O2
  for (const optLevel of ["O0", "O2"]) {
    const dir = join(workRoot, `native-${optLevel}`);
    mkdirSync(dir, { recursive: true });
    const compileSamplesMs = [];
    const runWallSamplesMs = [];
    const maxRssKbSamples = [];
    let binBytes = 0;

    for (let r = 0; r < runs; r++) {
      const iterDir = join(dir, `run-${r}`);
      mkdirSync(iterDir, { recursive: true });
      const compileStart = performance.now();
      const objs = [];

      for (const name of nativeFixtures) {
        const src = join(fixturesDir, name);
        const optBc = join(iterDir, `${name}.bc`);
        const obj = join(iterDir, `${name}.o`);
        mustRun(tools.opt.path, [`-passes=verify,default<${optLevel}>`, src, "-o", optBc]);
        mustRun(tools.llc.path, [
          "-mtriple=x86_64-unknown-linux-gnu",
          "-relocation-model=pic",
          `-${optLevel}`,
          "-filetype=obj",
          optBc,
          "-o",
          obj,
        ]);
        objs.push(obj);
      }

      const rtObj = join(iterDir, "runtime_probe.o");
      const mainObj = join(iterDir, "harness_main.o");
      const exe = join(iterDir, "n0_harness");
      const cEnv = optLevel === "O0"
        ? { ...process.env, NIX_HARDENING_ENABLE: "" }
        : process.env;
      const cFlags = [
        "-std=c99",
        "-Wall",
        "-Wextra",
        "-Werror",
        `-${optLevel}`,
      ];
      mustRun(tools.clang.path, [
        ...cFlags,
        "-c",
        join(here, "runtime_probe.c"),
        "-o",
        rtObj,
      ], { env: cEnv });
      mustRun(tools.clang.path, [
        ...cFlags,
        "-c",
        join(here, "harness_main.c"),
        "-o",
        mainObj,
      ], { env: cEnv });
      mustRun(tools.clang.path, ["-fuse-ld=lld", "-pthread", ...objs, rtObj, mainObj, "-o", exe]);
      compileSamplesMs.push(performance.now() - compileStart);
      binBytes = statSync(exe).size;

      const execRes = mustRun(exe, []);
      runWallSamplesMs.push(execRes.elapsedMs);
      const parsed = JSON.parse(execRes.stdout.trim());
      assert.equal(parsed.ok, true);
      assert.equal(parsed.score, 15158);
      maxRssKbSamples.push(parsed.maxrss_kb);
    }

    results.profiles[`x86_64-unknown-linux-gnu-${optLevel}`] = {
      triple: "x86_64-unknown-linux-gnu",
      optLevel: `-${optLevel}`,
      binaryBytes: binBytes,
      compileMs: summarize(compileSamplesMs),
      execWallMs: summarize(runWallSamplesMs),
      peakRssKb: summarize(maxRssKbSamples),
    };
  }

  // 2. Freestanding wasm32-unknown-unknown profile at -O0 and -O2 (zero imports)
  for (const optLevel of ["O0", "O2"]) {
    const dir = join(workRoot, `wasm32-${optLevel}`);
    mkdirSync(dir, { recursive: true });
    const compileSamplesMs = [];
    const execWallSamplesMs = [];
    let wasmBytes = 0;

    for (let r = 0; r < runs; r++) {
      const iterDir = join(dir, `run-${r}`);
      mkdirSync(iterDir, { recursive: true });
      const compileStart = performance.now();
      const src = join(fixturesDir, "wasm32_scalar.ll");
      const optBc = join(iterDir, "wasm32_scalar.bc");
      const obj = join(iterDir, "wasm32_scalar.o");
      const wasmOut = join(iterDir, "wasm32_scalar.wasm");

      mustRun(tools.opt.path, [`-passes=verify,default<${optLevel}>`, src, "-o", optBc]);
      mustRun(tools.llc.path, [
        "-mtriple=wasm32-unknown-unknown",
        `-${optLevel}`,
        "-filetype=obj",
        optBc,
        "-o",
        obj,
      ]);
      mustRun(tools["wasm-ld"].path, [
        "--no-entry",
        "--export=wrap_add_i32",
        "--export=safe_sdiv_i32",
        "--export=safe_srem_i32",
        "--export=score_direct",
        "--export=tail_direct_sum",
        "--export=tail_mutual_is_even",
        "--strip-all",
        obj,
        "-o",
        wasmOut,
      ]);
      compileSamplesMs.push(performance.now() - compileStart);

      const bytes = readFileSync(wasmOut);
      wasmBytes = bytes.length;
      const execStart = performance.now();
      const mod = new WebAssembly.Module(bytes);
      assert.deepEqual(WebAssembly.Module.imports(mod), [], "freestanding wasm32 scalar module must have zero imports");
      const inst = new WebAssembly.Instance(mod, {});
      const ex = inst.exports;

      assert.equal(ex.wrap_add_i32(2147483647, 1), -2147483648);
      assert.equal(ex.safe_sdiv_i32(7, 0), 0);
      assert.equal(ex.safe_sdiv_i32(-2147483648, -1), -2147483648);
      assert.equal(ex.safe_sdiv_i32(-7, 2), -3);
      assert.equal(ex.safe_srem_i32(-2147483648, -1), 0);
      assert.equal(ex.safe_srem_i32(7, 0), 0);
      assert.equal(ex.score_direct(0, 42), 42);
      assert.equal(ex.score_direct(1, 0), 13872);
      assert.equal(ex.score_direct(1048576, 12345), 15158);
      assert.equal(ex.tail_direct_sum(1000000), 1000000);
      assert.equal(ex.tail_mutual_is_even(1000000), 1);
      assert.equal(ex.tail_mutual_is_even(999999), 0);
      execWallSamplesMs.push(performance.now() - execStart);
    }

    results.profiles[`wasm32-unknown-unknown-${optLevel}`] = {
      triple: "wasm32-unknown-unknown",
      optLevel: `-${optLevel}`,
      wasmBytes,
      compileMs: summarize(compileSamplesMs),
      execWallMs: summarize(execWallSamplesMs),
    };
  }

  const output = JSON.stringify(results, null, 2);
  if (jsonOut) {
    mkdirSync(dirname(jsonOut), { recursive: true });
    writeFileSync(jsonOut, `${output}\n`);
  }
  console.log(output);
} finally {
  rmSync(workRoot, { recursive: true, force: true });
}
