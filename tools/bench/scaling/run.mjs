#!/usr/bin/env node
// Repeatable #2566 multicore scaling benchmark suite:
// compares Sequential Flick, Flick Native (1, 2, 4, N cores), and idiomatic Go
// (GOMAXPROCS=p) across CPU collections, skewed straggler fork/join, bounded
// scoped streams with slow consumer, cancellation storm + recovery, and a
// sequential negative control.
//
// Usage:
//   node tools/bench/scaling/run.mjs <flick-bin> [--cores 1,2,4,8] [--runs 5] [--smoke] [--out target/bench-scaling.json]
import { execFileSync, spawnSync } from "node:child_process";
import { mkdirSync, mkdtempSync, rmSync, statSync, writeFileSync } from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

import {
  makeCancelStormFl,
  makeCancelStormGo,
  makeCpuCollectionsFl,
  makeCpuCollectionsGo,
  makeScopedStreamFl,
  makeScopedStreamGo,
  makeSeqControlFl,
  makeSeqControlGo,
  makeSkewedStragglerFl,
  makeSkewedStragglerGo,
} from "./workloads.mjs";

const here = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(here, "../../..");

function parseArgs(argv) {
  const opts = {
    flickBin: null,
    cores: null,
    runs: 5,
    smoke: false,
    out: null,
  };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === "--cores") opts.cores = argv[++i].split(",").map(Number);
    else if (a === "--runs") opts.runs = Number(argv[++i]);
    else if (a === "--smoke") opts.smoke = true;
    else if (a === "--out") opts.out = argv[++i];
    else if (!a.startsWith("--") && !opts.flickBin) opts.flickBin = path.resolve(a);
  }
  if (!opts.flickBin) opts.flickBin = path.join(repoRoot, "target/release/flick");
  const avail = os.cpus().length;
  if (!opts.cores) {
    const base = [1, 2, 4, Math.min(8, avail)].filter((c) => c <= avail);
    opts.cores = [...new Set(base)].sort((a, b) => a - b);
  }
  if (opts.smoke) opts.runs = Math.min(opts.runs, 2);
  return opts;
}

function buildRusage(tmpDir) {
  const bin = path.join(tmpDir, "rusage");
  execFileSync("go", ["build", "-o", bin, "."], {
    cwd: path.join(repoRoot, "tools/bench/rusage"),
    stdio: ["ignore", "pipe", "pipe"],
  });
  return bin;
}

function buildGo(goSrc, tmpDir, name) {
  const dir = path.join(tmpDir, `go-${name}`);
  mkdirSync(dir, { recursive: true });
  writeFileSync(path.join(dir, "go.mod"), `module scaling_${name}\n\ngo 1.24\n`);
  writeFileSync(path.join(dir, "main.go"), goSrc);
  const bin = path.join(tmpDir, `go-${name}.bin`);
  execFileSync("go", ["build", "-o", bin, "."], { cwd: dir, stdio: "pipe" });
  return { bin, bytes: statSync(bin).size };
}

function buildNative(flickBin, flSrc, tmpDir, name, needsStream) {
  const flFile = path.join(tmpDir, `${name}.fl`);
  const outDir = path.join(tmpDir, `nat-${name}`);
  writeFileSync(flFile, flSrc);
  const args = ["build"];
  if (needsStream) args.push("--project", path.join(repoRoot, "tools/bench/fp/flick.toml"));
  args.push(flFile, "--target", "native", "--profile", "release", "--out-dir", outDir);
  if (!needsStream) args.push("--allow-tool", "opt", "--allow-tool", "llc", "--allow-tool", "clang");
  const env = {
    ...process.env,
    FLICK_STD_PATH: path.join(repoRoot, "packages/std"),
    FLICK_BACKENDS_PATH: path.join(repoRoot, "backends"),
  };
  const res = spawnSync(flickBin, args, { cwd: repoRoot, env, encoding: "utf8", maxBuffer: 32 << 20 });
  if (res.status !== 0) {
    throw new Error(`native build failed for ${name}:\n${res.stderr || res.stdout}`);
  }
  const bin = path.join(outDir, "app");
  return { bin, bytes: statSync(bin).size };
}

function measureOne(rusageBin, bin, runs, env) {
  const out = execFileSync(
    rusageBin,
    ["--runs", String(runs), "--gogc", "100", "--", bin],
    { env, encoding: "utf8", maxBuffer: 32 << 20 },
  );
  return JSON.parse(out);
}

function probeStats(bin, env) {
  const res = spawnSync(bin, [], { env: { ...env, FLICK_PAR_STATS: "1" }, encoding: "utf8" });
  if (res.status !== 0) throw new Error(`stats probe failed (${res.status}): ${res.stderr}`);
  const stdout = res.stdout.trim();
  let pool = null;
  for (const line of res.stderr.split(/\r?\n/)) {
    if (line.includes('"flick_par_pool"')) {
      try { pool = JSON.parse(line).flick_par_pool; } catch {}
    }
  }
  return { stdout, pool };
}

function statSummary(sample) {
  const wallMs = sample.wallMedianMs;
  const cpuMs = sample.cpuMinMs ?? 0;
  const p99Ms = sample.wallMaxMs ?? wallMs;
  const rssKb = sample.maxRssKb ?? 0;
  return {
    wallMs,
    p99Ms,
    cpuMs,
    cpuOverlap: wallMs > 0 ? cpuMs / wallMs : 1,
    rssKb,
    stdout: (sample.stdout ?? "").trim(),
  };
}

function fmt(x, d = 2) { return Number.isFinite(x) ? x.toFixed(d) : "n/a"; }

async function main() {
  const opts = parseArgs(process.argv.slice(2));
  const tmpDir = mkdtempSync(path.join(os.tmpdir(), "flick-scaling-"));
  const results = {
    meta: {
      hostCpus: os.cpus().length,
      cores: opts.cores,
      runs: opts.runs,
      smoke: opts.smoke,
      flickBin: opts.flickBin,
    },
    workloads: {},
  };

  try {
    const rusageBin = buildRusage(tmpDir);
    const sizes = opts.smoke
      ? { cpuN: 8192, cpuChunk: 256, skewChunks: 32, skewSize: 32, streamN: 4096, cancelWaves: 4, cancelChunks: 32, cancelSize: 32, seqSteps: 5000000 }
      : { cpuN: 131072, cpuChunk: 1024, skewChunks: 64, skewSize: 128, streamN: 32768, cancelWaves: 24, cancelChunks: 64, cancelSize: 64, seqSteps: 40000000 };

    const specs = [
      {
        name: "cpu_collections",
        flSeq: () => makeCpuCollectionsFl(sizes.cpuN, sizes.cpuChunk, 1, true),
        flPar: (p) => makeCpuCollectionsFl(sizes.cpuN, sizes.cpuChunk, p, false),
        goPar: (p) => makeCpuCollectionsGo(sizes.cpuN, sizes.cpuChunk, p),
      },
      {
        name: "skewed_straggler",
        flSeq: () => makeSkewedStragglerFl(sizes.skewChunks, sizes.skewSize, 1, true),
        flPar: (p) => makeSkewedStragglerFl(sizes.skewChunks, sizes.skewSize, p, false),
        goPar: (p) => makeSkewedStragglerGo(sizes.skewChunks, sizes.skewSize, p),
      },
      {
        name: "scoped_stream_backpressure",
        needsStream: true,
        flSeq: () => makeScopedStreamFl(sizes.streamN, 1, true),
        flPar: (p) => makeScopedStreamFl(sizes.streamN, p, false),
        goPar: (p) => makeScopedStreamGo(sizes.streamN, p),
      },
      {
        name: "cancel_storm",
        flSeq: () => makeCancelStormFl(sizes.cancelWaves, sizes.cancelChunks, sizes.cancelSize, 1, true),
        flPar: (p) => makeCancelStormFl(sizes.cancelWaves, sizes.cancelChunks, sizes.cancelSize, p, false),
        goPar: (p) => makeCancelStormGo(sizes.cancelWaves, sizes.cancelChunks, sizes.cancelSize, p),
      },
      {
        name: "seq_control",
        flSeq: () => makeSeqControlFl(sizes.seqSteps),
        flPar: () => makeSeqControlFl(sizes.seqSteps),
        goPar: () => makeSeqControlGo(sizes.seqSteps),
      },
    ];

    console.log(`\n=== #2566 Multicore Scaling Benchmark (cores=${opts.cores.join(",")}, runs=${opts.runs}) ===\n`);

    for (const sp of specs) {
      const seqNat = buildNative(opts.flickBin, sp.flSeq(), tmpDir, `${sp.name}_seq`, !!sp.needsStream);
      const seqEnv = { ...process.env, FLICK_MAX_WORKERS: "1" };
      const seqRes = statSummary(measureOne(rusageBin, seqNat.bin, opts.runs, seqEnv));
      const oracle = seqRes.stdout;
      console.log(`[${sp.name}] oracle="${oracle}"`);
      console.log(`  seq-flick   : wall=${fmt(seqRes.wallMs)}ms p99=${fmt(seqRes.p99Ms)}ms rss=${seqRes.rssKb}KB`);

      const perCore = {};
      let t1Flick = null;
      for (const p of opts.cores) {
        const flArt = buildNative(opts.flickBin, sp.flPar(p), tmpDir, `${sp.name}_fl_${p}`, !!sp.needsStream);
        const goArt = buildGo(sp.goPar(p), tmpDir, `${sp.name}_go_${p}`);
        const flEnv = { ...process.env, FLICK_MAX_WORKERS: String(p) };
        const goEnv = { ...process.env, GOMAXPROCS: String(p) };

        const flProbe = probeStats(flArt.bin, flEnv);
        if (flProbe.stdout !== oracle) {
          throw new Error(`${sp.name} Flick P=${p} stdout mismatch: got "${flProbe.stdout}", expected "${oracle}"`);
        }
        const flRes = statSummary(measureOne(rusageBin, flArt.bin, opts.runs, flEnv));
        const goRes = statSummary(measureOne(rusageBin, goArt.bin, opts.runs, goEnv));
        if (goRes.stdout !== oracle) {
          throw new Error(`${sp.name} Go P=${p} stdout mismatch: got "${goRes.stdout}", expected "${oracle}"`);
        }

        if (p === 1) t1Flick = flRes.wallMs;
        const speedup = t1Flick && flRes.wallMs > 0 ? t1Flick / flRes.wallMs : 1;
        const efficiency = speedup / p;
        const vsGo = goRes.wallMs > 0 ? flRes.wallMs / goRes.wallMs : 0;
        const vsSeq = seqRes.wallMs > 0 ? flRes.wallMs / seqRes.wallMs : 0;

        perCore[p] = {
          flick: flRes,
          go: goRes,
          pool: flProbe.pool,
          speedup,
          efficiency,
          flickOverGo: vsGo,
          flickOverSeq: vsSeq,
        };
        const poolNote = flProbe.pool
          ? ` overlap=${flProbe.pool.peak_overlap} steals=${flProbe.pool.steals} helps=${flProbe.pool.join_helps}`
          : "";
        console.log(
          `  P=${String(p).padEnd(2)} flick=${fmt(flRes.wallMs).padStart(7)}ms (p99=${fmt(flRes.p99Ms)}ms rss=${flRes.rssKb}KB cpu=${fmt(flRes.cpuOverlap)}x)`
          + ` | go=${fmt(goRes.wallMs).padStart(7)}ms (rss=${goRes.rssKb}KB)`
          + ` | fl/go=${fmt(vsGo)}x | T1/Tp=${fmt(speedup)}x eff=${fmt(efficiency * 100, 0)}%${poolNote}`,
        );
      }
      results.workloads[sp.name] = { oracle, sequential: seqRes, perCore };
      console.log("");
    }

    if (opts.out) {
      const outPath = path.resolve(opts.out);
      mkdirSync(path.dirname(outPath), { recursive: true });
      writeFileSync(outPath, `${JSON.stringify(results, null, 2)}\n`);
      console.log(`Wrote scaling report to ${outPath}`);
    }
  } finally {
    rmSync(tmpDir, { recursive: true, force: true });
  }
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
