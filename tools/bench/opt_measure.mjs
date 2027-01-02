// Reproducible #809 / #869 measurement harness for specialization and inlining
// decisions across JS and Go (debug vs release, or --baseline-flick vs
// --candidate-flick).
//
// Usage:
//   node tools/bench/opt_measure.mjs <flick-bin> [--samples 9] [--warmup 3] [--startup-runs 5]
//     [--seed 7] [--baseline-profile debug] [--candidate-profile release]
//     [--baseline-flick <bin>] [--candidate-flick <bin>] [--out <json-path>]

import { spawnSync } from "node:child_process";
import { existsSync, mkdirSync, readdirSync, readFileSync, rmSync, statSync, writeFileSync } from "node:fs";
import { cpus } from "node:os";
import { join, resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

import { buildRusage, measurePair } from "./index.mjs";
import { CASES } from "./opt_measure_cases.mjs";
import {
  classifyDelta,
  expectedChecksum,
  formatMarkdownReport,
  summarizeDistribution,
  verifyChecksum,
} from "./opt_measure_stats.mjs";

const here = import.meta.dirname;
const repoRoot = resolve(here, "../..");
const binExt = process.platform === "win32" ? ".exe" : "";
const exeName = `flick-main${binExt}`;

const run = (cmd, args, options = {}) => {
  const res = spawnSync(cmd, args, { encoding: "utf8", maxBuffer: 1 << 26, ...options });
  if (res.status !== 0) {
    throw new Error(`${cmd} ${args.join(" ")} failed (exit ${res.status}):\n${res.stderr || res.stdout}`);
  }
  return res.stdout;
};

const loadavg = () => {
  try {
    return readFileSync("/proc/loadavg", "utf8").split(" ").slice(0, 3).join(" ");
  } catch {
    return "unknown";
  }
};

const dirBytes = (dir, ext) => {
  let total = 0;
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    const p = join(dir, entry.name);
    if (entry.isDirectory()) total += dirBytes(p, ext);
    else if (!ext || entry.name.endsWith(ext)) total += statSync(p).size;
  }
  return total;
};

const parseArgs = (argv) => {
  const opts = {
    baselineFlick: null,
    candidateFlick: null,
    baselineProfile: "debug",
    candidateProfile: "release",
    samples: 9,
    warmup: 3,
    startupRuns: 5,
    seed: 7,
    out: join(repoRoot, "target/bench/opt-measure.json"),
  };
  const positional = [];
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === "--baseline-flick") opts.baselineFlick = resolve(argv[++i]);
    else if (a === "--candidate-flick") opts.candidateFlick = resolve(argv[++i]);
    else if (a === "--baseline-profile") opts.baselineProfile = argv[++i];
    else if (a === "--candidate-profile") opts.candidateProfile = argv[++i];
    else if (a === "--samples") opts.samples = Number(argv[++i]);
    else if (a === "--warmup") opts.warmup = Number(argv[++i]);
    else if (a === "--startup-runs") opts.startupRuns = Number(argv[++i]);
    else if (a === "--seed") opts.seed = Number(argv[++i]);
    else if (a === "--out") opts.out = resolve(argv[++i]);
    else positional.push(a);
  }
  const defaultFlick = positional[0] ? resolve(positional[0]) : null;
  opts.baselineFlick = opts.baselineFlick ?? defaultFlick;
  opts.candidateFlick = opts.candidateFlick ?? defaultFlick;
  if (!opts.baselineFlick || !opts.candidateFlick) {
    console.error("usage: node tools/bench/opt_measure.mjs <flick-bin> [--samples N] [--warmup N] [--seed N]");
    process.exit(2);
  }
  return opts;
};

const timedBuild = (flickBin, flFile, target, profile, outDir) => {
  rmSync(outDir, { recursive: true, force: true });
  const extra = target === "js" ? ["--runtime", "rt"] : ["--allow-tool", "go"];
  const args = ["build", flFile, "--target", target, ...extra, "--profile", profile, "--out-dir", outDir];
  const t0 = process.hrtime.bigint();
  run(flickBin, args, { cwd: repoRoot });
  const coldMs = Number(process.hrtime.bigint() - t0) / 1e6;
  const t1 = process.hrtime.bigint();
  run(flickBin, args, { cwd: repoRoot });
  const warmMs = Number(process.hrtime.bigint() - t1) / 1e6;
  return { coldMs, warmMs };
};

const measureJsSteadyInterleaved = async (baseDir, candDir, caseName, seed, iters, warmup, samples) => {
  const baseMod = await import(pathToFileURL(join(baseDir, "Main.js")).href);
  const candMod = await import(pathToFileURL(join(candDir, "Main.js")).href);
  const call = (mod) => (typeof mod.run_batch$2 === "function" ? mod.run_batch$2(seed, iters) : mod.run_batch(seed)(iters));
  for (let w = 0; w < warmup; w++) {
    verifyChecksum(caseName, "js", "baseline", call(baseMod), seed, iters);
    verifyChecksum(caseName, "js", "candidate", call(candMod), seed, iters);
  }
  const baseUs = [];
  const candUs = [];
  for (let s = 0; s < samples; s++) {
    const order = s % 2 === 0 ? ["base", "cand"] : ["cand", "base"];
    for (const which of order) {
      const mod = which === "base" ? baseMod : candMod;
      const t0 = process.hrtime.bigint();
      const chk = call(mod);
      const us = Number(process.hrtime.bigint() - t0) / 1e3;
      verifyChecksum(caseName, "js", which, chk, seed, iters);
      (which === "base" ? baseUs : candUs).push(us);
    }
  }
  return { baseUs, candUs };
};

const buildGoSteadyHarness = (goDir, fnName) => {
  const srcDir = join(goDir, "go/main");
  const harnessPath = join(srcDir, "opt_measure_harness.go");
  const mainGo = join(srcDir, "main.go");
  const origMain = readFileSync(mainGo, "utf8");
  if (!origMain.includes("F_Main__main(fb)")) {
    throw new Error(`unexpected Go main.go layout in ${mainGo}:\n${origMain}`);
  }
  writeFileSync(
    mainGo,
    origMain.replace("F_Main__main(fb)", "runOptMeasureHarness(fb)"),
  );
  writeFileSync(
    harnessPath,
    `package main

import (
\t"encoding/json"
\t"fmt"
\t"os"
\t"runtime"
\t"strconv"
\t"time"

\t"flick.app/flickrt"
\t. "flick.app/m_Main"
)

func runOptMeasureHarness(fb *flickrt.Fiber) {
\tmode := os.Args[1]
\tseed, _ := strconv.Atoi(os.Args[2])
\titers, _ := strconv.Atoi(os.Args[3])
\twarmup, _ := strconv.Atoi(os.Args[4])
\tsamples, _ := strconv.Atoi(os.Args[5])
\tvar last int32
\tfor w := 0; w < warmup; w++ {
\t\tlast = ${fnName}(fb, int32(seed), int32(iters))
\t}
\tif mode == "allocs" {
\t\truntime.GC()
\t\tvar m1, m2 runtime.MemStats
\t\truntime.ReadMemStats(&m1)
\t\tlast = ${fnName}(fb, int32(seed), int32(iters))
\t\truntime.ReadMemStats(&m2)
\t\tout, _ := json.Marshal(map[string]any{
\t\t\t"checksum": last,
\t\t\t"allocsPerBatch": m2.Mallocs - m1.Mallocs,
\t\t\t"bytesPerBatch": m2.TotalAlloc - m1.TotalAlloc,
\t\t})
\t\tfmt.Println(string(out))
\t\treturn
\t}
\tsampleUs := make([]float64, samples)
\tfor i := 0; i < samples; i++ {
\t\tt0 := time.Now()
\t\tlast = ${fnName}(fb, int32(seed), int32(iters))
\t\tsampleUs[i] = float64(time.Since(t0).Nanoseconds()) / 1e3
\t}
\tout, _ := json.Marshal(map[string]any{
\t\t"checksum": last,
\t\t"samplesUs": sampleUs,
\t})
\tfmt.Println(string(out))
}
`,
  );
  const harnessBin = join(goDir, `steady-harness${binExt}`);
  run("go", ["build", "-o", harnessBin, "."], {
    cwd: srcDir,
    env: { ...process.env, GOTOOLCHAIN: "local", CGO_ENABLED: "0" },
  });
  return harnessBin;
};

const measureGoSteadyInterleaved = (baseHarness, candHarness, caseName, seed, iters, warmup, samples) => {
  const baseUs = [];
  const candUs = [];
  for (let s = 0; s < samples; s++) {
    const order = s % 2 === 0 ? ["base", "cand"] : ["cand", "base"];
    for (const which of order) {
      const bin = which === "base" ? baseHarness : candHarness;
      const parsed = JSON.parse(
        run(bin, ["time", String(seed), String(iters), String(warmup), "1"], {
          env: { ...process.env, GOGC: process.env.GOGC ?? "400" },
        }),
      );
      verifyChecksum(caseName, "go", which, parsed.checksum, seed, iters);
      (which === "base" ? baseUs : candUs).push(parsed.samplesUs[0]);
    }
  }
  // Separate allocation measurement outside timing loop (#869).
  const baseAlloc = JSON.parse(
    run(baseHarness, ["allocs", String(seed), String(iters), String(warmup), "1"]),
  );
  const candAlloc = JSON.parse(
    run(candHarness, ["allocs", String(seed), String(iters), String(warmup), "1"]),
  );
  verifyChecksum(caseName, "go", "baseline-allocs", baseAlloc.checksum, seed, iters);
  verifyChecksum(caseName, "go", "candidate-allocs", candAlloc.checksum, seed, iters);
  return {
    baseUs,
    candUs,
    runtimeAllocs: {
      available: true,
      baseline: baseAlloc,
      candidate: candAlloc,
    },
  };
};

const runTelemetry = (telemetryBin, flFile, target) => {
  const raw = run(telemetryBin, [flFile, target], {
    cwd: repoRoot,
    env: { ...process.env, FLICK_STD_PATH: join(repoRoot, "packages/std") },
  });
  const parsed = JSON.parse(raw);
  const modKey = Object.keys(parsed.modules)[0];
  const m = parsed.modules[modKey];
  const reasons = Object.entries(m.eval.by_reason ?? {}).sort((a, b) => b[1] - a[1]);
  const bodies = [...(m.eval.body_invocations ?? [])].sort((a, b) => b.calls - a.calls);
  return {
    target,
    shapeBefore: m.shape_before,
    shapeAfter: m.shape_after,
    itemShapes: m.item_shapes,
    inlineStats: m.inline_stats,
    trialsAttempted: m.eval.trials_attempted,
    trialsAccepted: m.eval.trials_accepted,
    trialsDeclined: m.eval.trials_declined,
    totalSteps: m.eval.total_steps,
    peakConstructedBytes: m.eval.peak_constructed_bytes,
    peakFrameDepth: m.eval.peak_frame_depth,
    maxResidualNodes: m.eval.max_residual_nodes,
    byReason: m.eval.by_reason,
    topDeclineReason: reasons.length > 0 ? `${reasons[0][0]} (${reasons[0][1]})` : "none",
    bodyInvocations: bodies,
    topBody: bodies[0] ?? null,
    evalWallMs: m.eval_wall_nanos / 1e6,
    totalWallMs: m.total_wall_nanos / 1e6,
  };
};

const main = async () => {
  const opts = parseArgs(process.argv.slice(2));
  const workDir = join(repoRoot, "target/bench/opt-measure");
  rmSync(workDir, { recursive: true, force: true });
  mkdirSync(workDir, { recursive: true });

  const rusageBin = buildRusage(join(repoRoot, "target/bench"));
  run("cargo", ["build", "--release", "-p", "flick-core", "--example", "opt_telemetry"], { cwd: repoRoot });
  const telemetryBin = join(repoRoot, `target/release/examples/opt_telemetry${binExt}`);

  const gitRev = run("git", ["rev-parse", "--short", "HEAD"], { cwd: repoRoot }).trim();
  const jsMeta = JSON.parse(readFileSync(join(repoRoot, "backends/js/package/backend.json"), "utf8"));
  const goMeta = JSON.parse(readFileSync(join(repoRoot, "backends/go/package/backend.json"), "utf8"));
  const loadBefore = loadavg();

  const casesOut = [];
  const workloadsOut = [];

  for (const c of CASES) {
    const flFile = join(workDir, `${c.name}.fl`);
    writeFileSync(flFile, c.source);
    const expected = expectedChecksum(c.name, opts.seed, c.iters);

    const jsBaseDir = join(workDir, "js-base", c.name);
    const jsCandDir = join(workDir, "js-cand", c.name);
    const jsBaseBuild = timedBuild(opts.baselineFlick, flFile, "js", opts.baselineProfile, jsBaseDir);
    const jsCandBuild = timedBuild(opts.candidateFlick, flFile, "js", opts.candidateProfile, jsCandDir);
    const jsBaseEntry = join(jsBaseDir, "flick-main.js");
    const jsCandEntry = join(jsCandDir, "flick-main.js");
    const jsStartupBase = [];
    const jsStartupCand = [];
    for (let i = 0; i < opts.startupRuns; i++) {
      const order = i % 2 === 0 ? ["base", "cand"] : ["cand", "base"];
      for (const which of order) {
        const entry = which === "base" ? jsBaseEntry : jsCandEntry;
        const t0 = process.hrtime.bigint();
        const out = run(process.execPath, [entry, String(opts.seed), String(c.iters)]).trim();
        const ms = Number(process.hrtime.bigint() - t0) / 1e6;
        verifyChecksum(c.name, "js-startup", which, out, opts.seed, c.iters);
        (which === "base" ? jsStartupBase : jsStartupCand).push(ms);
      }
    }
    const jsSteady = await measureJsSteadyInterleaved(
      jsBaseDir,
      jsCandDir,
      c.name,
      opts.seed,
      c.iters,
      opts.warmup,
      opts.samples,
    );

    const goBaseDir = join(workDir, "go-base", c.name);
    const goCandDir = join(workDir, "go-cand", c.name);
    const goBaseBuild = timedBuild(opts.baselineFlick, flFile, "go", opts.baselineProfile, goBaseDir);
    const goCandBuild = timedBuild(opts.candidateFlick, flFile, "go", opts.candidateProfile, goCandDir);
    const goBaseBin = join(goBaseDir, exeName);
    const goCandBin = join(goCandDir, exeName);
    const goPair = measurePair(rusageBin, {
      runs: opts.startupRuns,
      gogc: process.env.GOGC ?? "400",
      goBin: goBaseBin,
      nativeBin: goCandBin,
      args: [String(opts.seed), String(c.iters)],
    });
    verifyChecksum(c.name, "go-startup", "baseline", goPair.go.stdout.trim(), opts.seed, c.iters);
    verifyChecksum(c.name, "go-startup", "candidate", goPair.native.stdout.trim(), opts.seed, c.iters);

    const goBaseSrcBytes = dirBytes(join(goBaseDir, "go/main"), ".go");
    const goCandSrcBytes = dirBytes(join(goCandDir, "go/main"), ".go");
    const goBaseBinBytes = statSync(goBaseBin).size;
    const goCandBinBytes = statSync(goCandBin).size;

    const goBaseHarness = buildGoSteadyHarness(goBaseDir, c.goFn);
    const goCandHarness = buildGoSteadyHarness(goCandDir, c.goFn);
    const goSteady = measureGoSteadyInterleaved(
      goBaseHarness,
      goCandHarness,
      c.name,
      opts.seed,
      c.iters,
      opts.warmup,
      opts.samples,
    );

    casesOut.push({
      name: c.name,
      iters: c.iters,
      expectedChecksum: expected,
      targets: {
        js: {
          buildMs: {
            baselineCold: jsBaseBuild.coldMs,
            baselineWarm: jsBaseBuild.warmMs,
            candidateCold: jsCandBuild.coldMs,
            candidateWarm: jsCandBuild.warmMs,
          },
          artifactBytes: {
            baseline: dirBytes(jsBaseDir, ".js"),
            candidate: dirBytes(jsCandDir, ".js"),
          },
          startup: {
            baseline: summarizeDistribution(jsStartupBase),
            candidate: summarizeDistribution(jsStartupCand),
            raw: { baselineMs: jsStartupBase, candidateMs: jsStartupCand },
          },
          steadyComparison: classifyDelta(jsSteady.baseUs, jsSteady.candUs),
          steadyRawUs: { baseline: jsSteady.baseUs, candidate: jsSteady.candUs },
          runtimeAllocs: {
            available: false,
            reason: "Node/V8 does not expose zero-overhead exact allocation counters; inferred IR allocation sites are reported in telemetry.",
          },
        },
        go: {
          buildMs: {
            baselineCold: goBaseBuild.coldMs,
            baselineWarm: goBaseBuild.warmMs,
            candidateCold: goCandBuild.coldMs,
            candidateWarm: goCandBuild.warmMs,
          },
          artifactBytes: {
            baseline: goBaseBinBytes,
            candidate: goCandBinBytes,
            baselineGoSource: goBaseSrcBytes,
            candidateGoSource: goCandSrcBytes,
          },
          startup: {
            baseline: summarizeDistribution([goPair.go.wallMinMs]),
            candidate: summarizeDistribution([goPair.native.wallMinMs]),
            cpuMs: { baseline: goPair.go.cpuMinMs, candidate: goPair.native.cpuMinMs },
          },
          steadyComparison: classifyDelta(goSteady.baseUs, goSteady.candUs),
          steadyRawUs: { baseline: goSteady.baseUs, candidate: goSteady.candUs },
          runtimeAllocs: goSteady.runtimeAllocs,
        },
      },
    });

    for (const target of ["js", "go"]) {
      workloadsOut.push({ name: c.name, ...runTelemetry(telemetryBin, flFile, target) });
    }
  }

  // Representative corpus workloads for evaluator timing & per-body invocation analysis (#809 AC 3).
  for (const [name, relPath] of [
    ["bench_calls", "tools/bench/calls.fl"],
    ["bench_option", "tools/bench/option.fl"],
  ]) {
    const abs = join(repoRoot, relPath);
    if (existsSync(abs)) {
      for (const target of ["js", "go"]) {
        workloadsOut.push({ name, ...runTelemetry(telemetryBin, abs, target) });
      }
    }
  }

  const report = {
    meta: {
      gitRev,
      cpu: cpus()[0]?.model ?? "unknown",
      node: process.version,
      go: run("go", ["version"]).trim(),
      rustc: run("rustc", ["--version"]).trim(),
      jsComponentVersion: `${jsMeta.identity?.version ?? "unknown"}@${(jsMeta.sha256 ?? "").slice(0, 12)}`,
      goComponentVersion: `${goMeta.identity?.version ?? "unknown"}@${(goMeta.sha256 ?? "").slice(0, 12)}`,
      seed: opts.seed,
      warmup: opts.warmup,
      samples: opts.samples,
      startupRuns: opts.startupRuns,
      baselineProfile: opts.baselineProfile,
      candidateProfile: opts.candidateProfile,
      loadBefore,
      loadAfter: loadavg(),
      command: `node tools/bench/opt_measure.mjs ${process.argv.slice(2).join(" ")}`,
    },
    cases: casesOut,
    workloads: workloadsOut,
  };

  mkdirSync(resolve(opts.out, ".."), { recursive: true });
  writeFileSync(opts.out, JSON.stringify(report, null, 2));
  console.log(formatMarkdownReport(report));
  console.log(`\nWrote full raw telemetry JSON to ${opts.out}`);
};

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  main().catch((err) => {
    console.error(err);
    process.exit(1);
  });
}
