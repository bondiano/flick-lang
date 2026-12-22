#!/usr/bin/env node
// Offscreen 10,000-sprite VM benchmark runner and structured reporter (#2176).
// Builds `vm/bench/sprites` once, runs uninstrumented timed passes (collecting
// per-frame CPU pack, GPU upload/encode/submit, GPU sync/wait, readback/verify,
// and peak RSS) plus `--stats-json` counter passes (init-only vs init+steady)
// to isolate exact steady-state per-frame VM and GPU counters.
import { execFileSync, spawn } from "node:child_process";
import { mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

import { readRss } from "../../tools/perf/rss.mjs";
import {
  assertBatchInvariants,
  deriveSteadyStateDeltas,
  formatReportMarkdown,
  percentile,
  round,
  summarizeSamplesNs,
} from "./sprites-report.mjs";

export {
  assertBatchInvariants,
  deriveSteadyStateDeltas,
  formatReportMarkdown,
  percentile,
  summarizeSamplesNs,
};

const REPO_ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../..");
const PROJECT_DIR = path.join(REPO_ROOT, "vm/bench/sprites");

const runVmWithRss = (command, args, { cwd, env }) =>
  new Promise((resolve, reject) => {
    const child = spawn(command, args, { cwd, env, stdio: ["ignore", "pipe", "pipe"] });
    const stdoutChunks = [];
    const stderrChunks = [];
    let peakRssMiB = null;
    const poll = () => {
      if (!child.pid) return;
      try {
        const sample = readRss(child.pid);
        const candidate = Math.max(
          Number.isFinite(sample.current) ? sample.current : 0,
          Number.isFinite(sample.peak) ? sample.peak : 0,
        );
        if (candidate > 0) {
          peakRssMiB = peakRssMiB == null ? candidate : Math.max(peakRssMiB, candidate);
        }
      } catch {
        // Process already exited or /proc unavailable on this platform.
      }
    };
    const timer = setInterval(poll, 10);
    timer.unref();
    poll();
    child.stdout.on("data", (chunk) => stdoutChunks.push(chunk));
    child.stderr.on("data", (chunk) => stderrChunks.push(chunk));
    child.on("error", (err) => {
      clearInterval(timer);
      reject(err);
    });
    child.on("close", (code, signal) => {
      clearInterval(timer);
      const stdout = Buffer.concat(stdoutChunks).toString("utf8");
      const stderr = Buffer.concat(stderrChunks).toString("utf8");
      if (code !== 0) {
        reject(
          new Error(
            `${command} ${args.join(" ")} failed (code=${code}, signal=${signal}):\n${stderr || stdout}`,
          ),
        );
        return;
      }
      resolve({
        stdout,
        stderr,
        peakRssMiB: peakRssMiB == null ? null : round(peakRssMiB, 2),
      });
    });
  });

const parseCli = (argv) => {
  const opts = {
    flick: path.join(REPO_ROOT, "target/release/flick"),
    vm: path.join(REPO_ROOT, "target/release/flick-vm"),
    profile: "release",
    tier: "engine",
    native: "on",
    sprites: [64, 10000],
    warmup: 5,
    frames: 30,
    width: 512,
    height: 512,
    sync: "per-frame",
    out: path.join(REPO_ROOT, "target/bench-sprites/report.json"),
  };
  for (let i = 0; i < argv.length; i += 1) {
    const flag = argv[i];
    const next = argv[i + 1];
    if (flag === "--flick") opts.flick = path.resolve(next), (i += 1);
    else if (flag === "--vm") opts.vm = path.resolve(next), (i += 1);
    else if (flag === "--profile") opts.profile = next, (i += 1);
    else if (flag === "--tier") opts.tier = next, (i += 1);
    else if (flag === "--native") opts.native = next, (i += 1);
    else if (flag === "--sprites") {
      opts.sprites = next.split(",").map((s) => Number.parseInt(s.trim(), 10));
      i += 1;
    } else if (flag === "--warmup") opts.warmup = Number.parseInt(next, 10), (i += 1);
    else if (flag === "--frames") opts.frames = Number.parseInt(next, 10), (i += 1);
    else if (flag === "--width") opts.width = Number.parseInt(next, 10), (i += 1);
    else if (flag === "--height") opts.height = Number.parseInt(next, 10), (i += 1);
    else if (flag === "--sync") opts.sync = next, (i += 1);
    else if (flag === "--out") opts.out = path.resolve(next), (i += 1);
    else throw new Error(`unknown flag: ${flag}`);
  }
  return opts;
};

const runMain = async () => {
  const opts = parseCli(process.argv.slice(2));
  const outDir = path.join(REPO_ROOT, "target/bench-sprites");
  rmSync(outDir, { recursive: true, force: true });
  mkdirSync(outDir, { recursive: true });

  const env = {
    ...process.env,
    FLICK_STD_PATH: process.env.FLICK_STD_PATH || path.join(REPO_ROOT, "packages/std"),
  };

  execFileSync(
    opts.flick,
    [
      "build",
      "--project",
      PROJECT_DIR,
      "--target",
      "vm",
      "--profile",
      "release",
      "--quiet",
      "--color",
      "never",
      "--out-dir",
      outDir,
    ],
    { cwd: REPO_ROOT, env, stdio: "inherit" },
  );

  const imagePath = path.join(outDir, "main.fvm");
  const vmBaseArgs = ["run", "--vm-tier", opts.tier];
  if (opts.tier === "engine") {
    vmBaseArgs.push("--native", opts.native);
  }

  const cases = [];
  let adapterMeta = null;

  for (const spriteCount of opts.sprites) {
    const commonAppArgs = [
      "--sprites",
      String(spriteCount),
      "--width",
      String(opts.width),
      "--height",
      String(opts.height),
      "--sync",
      opts.sync,
    ];

    // 1. Uninstrumented timed run (zero VM counter / timestamp query overhead).
    const timedRun = await runVmWithRss(
      opts.vm,
      [
        ...vmBaseArgs,
        imagePath,
        "--",
        ...commonAppArgs,
        "--warmup",
        String(opts.warmup),
        "--frames",
        String(opts.frames),
        "--verify",
        "on",
      ],
      { cwd: REPO_ROOT, env },
    );
    const timedJson = JSON.parse(timedRun.stdout.trim());
    const cpuTotalNs = timedJson.pack_ns.map(
      (pack, idx) => Number(pack) + Number(timedJson.encode_submit_ns[idx]),
    );

    // 2. Instrumented init-only run (`--warmup 0 --frames 0 --verify off`).
    const initStatsPath = path.join(outDir, `stats-init-${spriteCount}.json`);
    await runVmWithRss(
      opts.vm,
      [
        ...vmBaseArgs,
        "--stats-json",
        initStatsPath,
        imagePath,
        "--",
        ...commonAppArgs,
        "--warmup",
        "0",
        "--frames",
        "0",
        "--verify",
        "off",
      ],
      { cwd: REPO_ROOT, env },
    );
    const initStats = JSON.parse(readFileSync(initStatsPath, "utf8"));

    // 3. Instrumented steady-state run (`--warmup W --frames M --verify off`).
    const fullStatsPath = path.join(outDir, `stats-full-${spriteCount}.json`);
    await runVmWithRss(
      opts.vm,
      [
        ...vmBaseArgs,
        "--stats-json",
        fullStatsPath,
        imagePath,
        "--",
        ...commonAppArgs,
        "--warmup",
        String(opts.warmup),
        "--frames",
        String(opts.frames),
        "--verify",
        "off",
      ],
      { cwd: REPO_ROOT, env },
    );
    const fullStats = JSON.parse(readFileSync(fullStatsPath, "utf8"));

    const steadyState = deriveSteadyStateDeltas(initStats, fullStats, opts.warmup + opts.frames);
    adapterMeta = {
      name: fullStats.gpu.adapter_name,
      deviceType: fullStats.gpu.adapter_device_type,
      isSoftware: fullStats.gpu.adapter_is_software,
      backend: fullStats.gpu.adapter_backend,
      driver: fullStats.gpu.adapter_driver,
      driverInfo: fullStats.gpu.adapter_driver_info,
      timestampQueriesSupported: fullStats.gpu.timestamp_queries_supported,
    };

    cases.push({
      sprites: spriteCount,
      instanceStrideBytes: timedJson.instance_stride_bytes,
      init: {
        deviceOpenMs: round(Number(timedJson.device_open_ns) / 1e6, 3),
        sceneInitMs: round(Number(timedJson.scene_init_ns) / 1e6, 3),
      },
      readbackVerifyMs: round(Number(timedJson.readback_verify_ns) / 1e6, 3),
      presentationMode: "offscreen",
      presentationWaitMs: null,
      timings: {
        cpuPack: summarizeSamplesNs(timedJson.pack_ns),
        cpuEncodeSubmit: summarizeSamplesNs(timedJson.encode_submit_ns),
        cpuTotal: summarizeSamplesNs(cpuTotalNs),
        gpuSync: summarizeSamplesNs(timedJson.gpu_sync_ns),
        finalDrainMs: round(Number(timedJson.final_drain_ns) / 1e6, 3),
      },
      memory: {
        vmPeakLiveObjects: fullStats.peak_live_objects,
        vmPeakLiveBytes: fullStats.peak_live_bytes,
        gpuPeakLiveResources: fullStats.gpu.peak_live_resources,
        gpuPeakBytes: fullStats.gpu.peak_gpu_bytes,
        processPeakRssMiB: timedRun.peakRssMiB,
      },
      verify: timedJson.verify,
      steadyState,
      stats: fullStats,
      initStats,
    });
  }

  assertBatchInvariants(cases);

  const cpus = os.cpus();
  const report = {
    schema: 1,
    timestamp: new Date().toISOString(),
    environment: {
      os: `${os.type()} ${os.release()} (${process.platform})`,
      arch: os.arch(),
      cpuModel: cpus[0]?.model?.trim() || "unknown",
      cpuCount: cpus.length,
      buildProfile: opts.profile,
      tier: opts.tier,
      native: opts.tier === "engine" ? opts.native === "on" : false,
    },
    adapter: adapterMeta,
    config: {
      width: opts.width,
      height: opts.height,
      warmupFrames: opts.warmup,
      measuredFrames: opts.frames,
      syncPolicy: opts.sync === "pipelined" ? "pipelined-4-await-drain" : "per-frame-await-submission",
      presentationMode: "offscreen",
    },
    cases,
  };

  mkdirSync(path.dirname(opts.out), { recursive: true });
  writeFileSync(opts.out, `${JSON.stringify(report, null, 2)}\n`);
  console.log(formatReportMarkdown(report));
  console.log(`\nStructured JSON written to ${path.relative(REPO_ROOT, opts.out)}`);
};

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  runMain().catch((err) => {
    console.error(`error: ${err.message}`);
    process.exit(1);
  });
}
