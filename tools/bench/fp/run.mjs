#!/usr/bin/env node
// Idiomatic FP & Explicit Effects Performance Suite runner (#2548).
//
// Keeps high-level idiomatic Flick source visible, audits against manual-loop
// cheats and deliberate omissions, verifies negative semantic guards, checks
// `--no-opt` debug usability, and measures Manual Go, Flick->Go, VM Reference,
// VM Engine (off/on), Flick->Native, and applicable Wasm profiles with honest
// target-gap reporting.
//
//   node tools/bench/fp/run.mjs --flick target/debug/flick [--runs 3] \
//     [--only name1,name2] [--out target/bench-fp.json] [--no-opt] [--skip-wasm]
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

import { auditPrimarySource, runAntiCheatMutationSuite } from "./audit.mjs";
import {
  buildRusageHelper,
  commandVersion,
  runNegativeChecks,
  runWorkloadSuite,
} from "./lanes.mjs";
import { diagnoseExpensiveAbstraction, formatMarkdownReport } from "./metrics.mjs";

const fpDir = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(fpDir, "../../..");

export function parseCliArgs(argv) {
  const opts = {
    flickBin: path.join(repoRoot, "target/debug/flick"),
    runs: 3,
    only: null,
    out: path.join(repoRoot, "target/bench-fp.json"),
    noOpt: false,
    skipWasm: false,
  };
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (arg === "--flick") opts.flickBin = path.resolve(argv[++i]);
    else if (arg === "--runs") opts.runs = Number.parseInt(argv[++i], 10);
    else if (arg === "--only") opts.only = new Set(argv[++i].split(",").filter(Boolean));
    else if (arg === "--out") opts.out = path.resolve(argv[++i]);
    else if (arg === "--no-opt") opts.noOpt = true;
    else if (arg === "--skip-wasm") opts.skipWasm = true;
    else if (!arg.startsWith("-")) opts.flickBin = path.resolve(arg);
    else throw new Error(`unknown option: ${arg}`);
  }
  if (!Number.isInteger(opts.runs) || opts.runs < 1) {
    throw new Error(`--runs must be a positive integer (got ${opts.runs})`);
  }
  return opts;
}

export function runSuite(opts) {
  const manifest = JSON.parse(readFileSync(path.join(fpDir, "workloads.json"), "utf8"));

  // 1. Always audit every primary FP workload source & verify anti-cheat mutation suite first.
  const mutations = runAntiCheatMutationSuite(manifest, fpDir);
  const selected = opts.only
    ? manifest.workloads.filter((w) => opts.only.has(w.name))
    : manifest.workloads;
  if (selected.length === 0) {
    throw new Error(`--only matched zero workloads in ${path.join(fpDir, "workloads.json")}`);
  }

  let primaryAuditsPassed = 0;
  for (const w of selected) {
    const src = readFileSync(path.join(fpDir, w.flick), "utf8");
    const audit = auditPrimarySource(w, src);
    if (!audit.ok) {
      throw new Error(`primary source audit failed:\n${audit.violations.join("\n")}`);
    }
    primaryAuditsPassed++;
  }

  const tmpParent = path.join(repoRoot, "target/tmp");
  const wasmtimeCache = process.env.FLICK_WASMTIME_CACHE_DIR || path.join(tmpParent, "wasmtime-cache");
  mkdirSync(wasmtimeCache, { recursive: true });
  const tmpDir = mkdtempSync(path.join(tmpParent, "bench-fp-"));
  const env = {
    ...process.env,
    FLICK_STD_PATH: path.join(repoRoot, "packages/std"),
    FLICK_BACKENDS_PATH: path.join(repoRoot, "backends"),
    FLICK_WASMTIME_CACHE_DIR: wasmtimeCache,
    GOGC: "100",
  };

  try {
    const rusageBin = buildRusageHelper(repoRoot, tmpDir);
    const optVer = commandVersion("opt", ["--version"]);
    const llcVer = commandVersion("llc", ["--version"]);
    const clangVer = commandVersion("clang", ["--version"]);
    const wasmLdVer = commandVersion("wasm-ld", ["--version"]);
    const hasNativeTools = Boolean(optVer && llcVer && clangVer);
    const hasWasmTools = Boolean(hasNativeTools && wasmLdVer);

    // 2. Verify all 4 negative semantic guard fixtures reject with expected diagnostic codes.
    const negativeChecks = runNegativeChecks(opts.flickBin, manifest, fpDir, repoRoot, env);

    // 3. Execute all selected workloads across lanes.
    const rows = selected.map((w) => {
      const row = runWorkloadSuite({
        workload: w,
        fpDir,
        repoRoot,
        flickBin: opts.flickBin,
        rusageBin,
        tmpDir,
        runs: opts.runs,
        env,
        hasNativeTools,
        hasWasmTools,
        noOpt: opts.noOpt,
        skipWasm: opts.skipWasm,
      });
      row.expensiveAbstraction = diagnoseExpensiveAbstraction(w, row);
      return row;
    });

    const report = {
      schemaVersion: 1,
      issue: 2548,
      recordedAt: new Date().toISOString(),
      gitRevision: commandVersion("git", ["rev-parse", "HEAD"]),
      linkedSuites: manifest.linkedSuites,
      environment: {
        os: `${os.platform()} ${os.release()} ${os.arch()}`,
        cpu: os.cpus()[0]?.model ?? "unknown",
        cpuCount: os.cpus().length,
        goVersion: commandVersion("go", ["version"]),
        nodeVersion: process.version,
        llvmOpt: optVer,
        llvmClang: clangVer,
        wasmLd: wasmLdVer,
        runs: opts.runs,
        noOpt: opts.noOpt,
        skipWasm: opts.skipWasm,
      },
      antiCheat: {
        primaryAuditsPassed,
        mutations,
      },
      negativeChecks,
      rows,
    };

    mkdirSync(path.dirname(opts.out), { recursive: true });
    writeFileSync(opts.out, `${JSON.stringify(report, null, 2)}\n`);
    return report;
  } finally {
    rmSync(tmpDir, { recursive: true, force: true });
  }
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const opts = parseCliArgs(process.argv.slice(2));
  const report = runSuite(opts);
  console.log(formatMarkdownReport(report));
  console.log(`\nRaw JSON report written to ${opts.out}`);
}
