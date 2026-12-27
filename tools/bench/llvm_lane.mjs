// Opt-in Go vs LLVM vs VM benchmark lane (#2527).
//
// Measures manual Go, Flick->Go, VM Engine (accel off/on), and Flick->LLVM
// native executables on frozen workloads with >= 5 alternating paired runs,
// peak process RSS, spread, predeclared uncertainty rules, separate compile
// latency/RSS, and machine-readable JSON output.
//
//   node tools/bench/llvm_lane.mjs <flick-bin> [--runs 5] [--out target/bench-llvm.json] [--only name1,name2]
import { execFileSync, spawnSync } from "node:child_process";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, statSync, writeFileSync } from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

const here = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(here, "../..");
const llvmBenchDir = path.join(here, "llvm");
const binExt = process.platform === "win32" ? ".exe" : "";

/**
 * Classifies an LLVM vs Manual Go comparison under the predeclared uncertainty rule.
 * A simultaneous win requires BOTH lower wall median AND lower peak RSS outside
 * the relative noise band, with bounded wall spread.
 */
export function classifyComparison(llvmStats, goStats, rule) {
  const band = rule.relativeNoiseBand ?? 0.05;
  const maxSpread = rule.maxSpreadRatio ?? 0.25;
  const wallRatio = goStats.wallMedianMs > 0 ? llvmStats.wallMedianMs / goStats.wallMedianMs : 1;
  const rssRatio = goStats.maxRssKb > 0 ? llvmStats.maxRssKb / goStats.maxRssKb : 1;
  const llvmSpread = llvmStats.wallMedianMs > 0 ? llvmStats.wallSpreadMs / llvmStats.wallMedianMs : 0;
  const goSpread = goStats.wallMedianMs > 0 ? goStats.wallSpreadMs / goStats.wallMedianMs : 0;

  if (llvmSpread > maxSpread || goSpread > maxSpread) {
    return { verdict: "noisy", wallRatio, rssRatio, llvmSpread, goSpread };
  }
  const timeWin = wallRatio < 1 - band;
  const rssWin = rssRatio < 1 - band;
  const timeLoss = wallRatio > 1 + band;
  const rssLoss = rssRatio > 1 + band;

  if (timeWin && rssWin) {
    return { verdict: "win", wallRatio, rssRatio, llvmSpread, goSpread };
  }
  if (timeLoss || rssLoss) {
    return { verdict: "loss", wallRatio, rssRatio, llvmSpread, goSpread };
  }
  return { verdict: "tie", wallRatio, rssRatio, llvmSpread, goSpread };
}

/** Verifies stdout matches the independent expected checksum exactly. */
export function verifyChecksum(workloadName, laneName, actualStdout, expectedStdout) {
  if (actualStdout !== expectedStdout) {
    throw new Error(
      `${workloadName} [${laneName}]: checksum mismatch: expected ${JSON.stringify(expectedStdout)}, got ${JSON.stringify(actualStdout)}`,
    );
  }
}

function commandVersion(cmd, args) {
  const res = spawnSync(cmd, args, { encoding: "utf8" });
  if (res.error || res.status !== 0) return null;
  return (res.stdout || res.stderr || "").trim().split("\n")[0] ?? null;
}

function buildRusage(tmpDir) {
  const bin = path.join(tmpDir, `rusage${binExt}`);
  execFileSync("go", ["build", "-o", bin, "."], {
    cwd: path.join(here, "rusage"),
    stdio: ["ignore", "pipe", "pipe"],
  });
  return bin;
}

function measureCompile(rusageBin, cmd, args, cwd, env) {
  const res = spawnSync(rusageBin, ["--runs", "1", "--", cmd, ...args], {
    cwd,
    env,
    encoding: "utf8",
    maxBuffer: 32 << 20,
  });
  if (res.status !== 0) {
    return { ok: false, stderr: (res.stderr || res.stdout || "").trim() };
  }
  const parsed = JSON.parse(res.stdout);
  return {
    ok: true,
    wallMs: parsed.wallMedianMs,
    cpuMs: parsed.cpuMinMs,
    compilerMaxRssKb: parsed.maxRssKb,
  };
}

function runRusagePair(rusageBin, goBin, llvmBin, runs, gogc, env) {
  const out = execFileSync(
    rusageBin,
    ["--runs", String(runs), "--gogc", String(gogc), "--pair", goBin, llvmBin],
    { env, encoding: "utf8", maxBuffer: 32 << 20 },
  );
  return JSON.parse(out);
}

function runRusageSingle(rusageBin, cmdArgs, runs, gogc, env) {
  const out = execFileSync(
    rusageBin,
    ["--runs", String(runs), "--gogc", String(gogc), "--", ...cmdArgs],
    { env, encoding: "utf8", maxBuffer: 32 << 20 },
  );
  return JSON.parse(out);
}

export function formatMarkdownSummary(report) {
  const lines = [
    "| Workload | Manual Go (ms / KiB) | Flick->Go (ms / KiB) | VM Engine on (ms / KiB) | LLVM Native (ms / KiB) | LLVM/Go Time | LLVM/Go RSS | Verdict |",
    "| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |",
  ];
  const fmt = (lane) => {
    if (!lane || lane.status !== "passed") return lane?.status ?? "untested";
    return `${lane.run.wallMedianMs.toFixed(2)} ms / ${lane.run.maxRssKb} KiB`;
  };
  for (const row of report.rows) {
    const cmp = row.comparison;
    const tRatio = cmp ? `${cmp.wallRatio.toFixed(2)}x` : "-";
    const rRatio = cmp ? `${cmp.rssRatio.toFixed(2)}x` : "-";
    const verdict = cmp ? cmp.verdict : row.lanes.llvmNative.status;
    lines.push(
      `| \`${row.name}\` | ${fmt(row.lanes.manualGo)} | ${fmt(row.lanes.flickGo)} | ${fmt(row.lanes.vmEngineOn)} | ${fmt(row.lanes.llvmNative)} | ${tRatio} | ${rRatio} | ${verdict} |`,
    );
  }
  return lines.join("\n");
}

function runWorkload(flickBin, rusageBin, tmpDir, workload, runs, rule, env, hasLlvm, rangeOpt, profile, lto) {
  const workDir = path.join(tmpDir, workload.name);
  mkdirSync(workDir, { recursive: true });
  const flickFile = path.join(llvmBenchDir, workload.flick);
  const goSrcDir = path.join(llvmBenchDir, workload.goDir);
  const gogc = "100";

  // 1. Build Manual Go counterpart.
  const manualGoBin = path.join(workDir, `manual-go${binExt}`);
  const manualBuild = measureCompile(
    rusageBin,
    "go",
    ["build", "-o", manualGoBin, "."],
    goSrcDir,
    env,
  );
  if (!manualBuild.ok) {
    throw new Error(`${workload.name}: manual Go build failed:\n${manualBuild.stderr}`);
  }
  const manualGoBytes = statSync(manualGoBin).size;

  // 2. Build Flick -> Go executable.
  const flickGoOut = path.join(workDir, "flick-go");
  const flickGoBuild = measureCompile(
    rusageBin,
    flickBin,
    ["build", flickFile, "--target", "go", "--profile", "release", "--out-dir", flickGoOut, "--allow-tool", "go"],
    repoRoot,
    env,
  );
  let flickGoLane;
  if (flickGoBuild.ok) {
    const flickGoBin = path.join(flickGoOut, `flick-main${binExt}`);
    const run = runRusageSingle(rusageBin, [flickGoBin], runs, gogc, env);
    verifyChecksum(workload.name, "flickGo", run.stdout, workload.expectedStdout);
    flickGoLane = { status: "passed", compile: flickGoBuild, artifactBytes: statSync(flickGoBin).size, run };
  } else {
    flickGoLane = { status: "failed", error: flickGoBuild.stderr };
  }

  // 3. Build Flick -> LLVM Native executable (when LLVM 23 toolchain is on PATH).
  let llvmLane;
  let manualGoRun;
  let comparison = null;
  if (!hasLlvm) {
    llvmLane = { status: "unavailable", reason: "opt/llc/clang not found on PATH (enter `nix develop .#llvm`)" };
    manualGoRun = runRusageSingle(rusageBin, [manualGoBin], runs, gogc, env);
    verifyChecksum(workload.name, "manualGo", manualGoRun.stdout, workload.expectedStdout);
  } else {
    const llvmOut = path.join(workDir, "flick-llvm");
    const llvmArgs = [
      "build",
      flickFile,
      "--target",
      "native",
      "--profile",
      profile,
      "--out-dir",
      llvmOut,
      "--allow-tool",
      "opt",
      "--allow-tool",
      "llc",
      "--allow-tool",
      "clang",
      "--range-opt",
      rangeOpt ? "true" : "false",
    ];
    if (lto) {
      llvmArgs.push("--lto", lto);
    }
    const llvmBuild = measureCompile(
      rusageBin,
      flickBin,
      llvmArgs,
      repoRoot,
      env,
    );
    if (!llvmBuild.ok) {
      if (workload.llvmExpected === "refused") {
        llvmLane = { status: "refused", reason: llvmBuild.stderr.split("\n").find((l) => l.includes("error[")) ?? llvmBuild.stderr };
        manualGoRun = runRusageSingle(rusageBin, [manualGoBin], runs, gogc, env);
        verifyChecksum(workload.name, "manualGo", manualGoRun.stdout, workload.expectedStdout);
      } else {
        throw new Error(`${workload.name}: LLVM native build unexpectedly failed:\n${llvmBuild.stderr}`);
      }
    } else {
      const llvmBin = path.join(llvmOut, `app${binExt}`);
      const paired = runRusagePair(rusageBin, manualGoBin, llvmBin, runs, gogc, env);
      verifyChecksum(workload.name, "manualGo", paired.go.stdout, workload.expectedStdout);
      verifyChecksum(workload.name, "llvmNative", paired.native.stdout, workload.expectedStdout);
      manualGoRun = paired.go;
      llvmLane = {
        status: "passed",
        compile: llvmBuild,
        artifactBytes: statSync(llvmBin).size,
        run: paired.native,
      };
      comparison = classifyComparison(paired.native, paired.go, rule);
    }
  }

  // 4. VM Engine (accel off & accel on) via compiled standalone image.
  const vmOut = path.join(workDir, "flick-vm");
  const vmBuild = measureCompile(
    rusageBin,
    flickBin,
    ["build", flickFile, "--target", "vm", "--profile", "release", "--out-dir", vmOut],
    repoRoot,
    env,
  );
  let vmOffLane = { status: "unavailable" };
  let vmOnLane = { status: "unavailable" };
  if (vmBuild.ok) {
    const img = path.join(vmOut, "main.fvm");
    const imgBytes = existsSync(img) ? statSync(img).size : 0;
    if (imgBytes > 0) {
      const offRun = runRusageSingle(
        rusageBin,
        [flickBin, "run", "--target", "vm", "--vm-tier", "engine", "--native", "off", img],
        1,
        gogc,
        env,
      );
      verifyChecksum(workload.name, "vmEngineOff", offRun.stdout, workload.expectedStdout);
      vmOffLane = { status: "passed", compile: vmBuild, artifactBytes: imgBytes, run: offRun };

      const onRun = runRusageSingle(
        rusageBin,
        [flickBin, "run", "--target", "vm", "--vm-tier", "engine", "--native", "on", img],
        Math.min(runs, 3),
        gogc,
        env,
      );
      verifyChecksum(workload.name, "vmEngineOn", onRun.stdout, workload.expectedStdout);
      vmOnLane = { status: "passed", compile: vmBuild, artifactBytes: imgBytes, run: onRun };
    }
  }

  return {
    name: workload.name,
    category: workload.category,
    expectedStdout: workload.expectedStdout,
    comparison,
    lanes: {
      manualGo: { status: "passed", compile: manualBuild, artifactBytes: manualGoBytes, run: manualGoRun },
      flickGo: flickGoLane,
      vmEngineOff: vmOffLane,
      vmEngineOn: vmOnLane,
      llvmNative: llvmLane,
    },
  };
}

function parseArgs(argv) {
  const opts = {
    flickBin: null,
    runs: 5,
    out: path.join(repoRoot, "target/bench-llvm.json"),
    only: null,
    rangeOpt: true,
    profile: "release",
    lto: null,
  };
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (arg === "--runs") opts.runs = Number.parseInt(argv[++i], 10);
    else if (arg === "--out") opts.out = path.resolve(argv[++i]);
    else if (arg === "--only") opts.only = new Set(argv[++i].split(",").filter(Boolean));
    else if (arg === "--range-opt") opts.rangeOpt = argv[++i] !== "false";
    else if (arg === "--profile") opts.profile = argv[++i];
    else if (arg === "--lto") opts.lto = argv[++i];
    else if (!opts.flickBin) opts.flickBin = path.resolve(arg);
  }
  if (!opts.flickBin) opts.flickBin = path.join(repoRoot, "target/debug/flick");
  if (!Number.isInteger(opts.runs) || opts.runs < 5) {
    throw new Error(`--runs must be an integer >= 5 (got ${opts.runs})`);
  }
  return opts;
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const opts = parseArgs(process.argv.slice(2));
  const manifest = JSON.parse(readFileSync(path.join(llvmBenchDir, "workloads.json"), "utf8"));
  const tmpParent = path.join(repoRoot, "target/tmp");
  mkdirSync(tmpParent, { recursive: true });
  const tmpDir = mkdtempSync(path.join(tmpParent, "bench-llvm-"));
  const env = { ...process.env, FLICK_STD_PATH: path.join(repoRoot, "packages/std"), GOGC: "100" };
  try {
    const rusageBin = buildRusage(tmpDir);
    const optVer = commandVersion("opt", ["--version"]);
    const llcVer = commandVersion("llc", ["--version"]);
    const clangVer = commandVersion("clang", ["--version"]);
    const hasLlvm = Boolean(optVer && llcVer && clangVer);

    const workloads = opts.only
      ? manifest.workloads.filter((w) => opts.only.has(w.name))
      : manifest.workloads;
    const rows = workloads.map((w) =>
      runWorkload(
        opts.flickBin,
        rusageBin,
        tmpDir,
        w,
        opts.runs,
        manifest.uncertaintyRule,
        env,
        hasLlvm,
        opts.rangeOpt,
        opts.profile,
        opts.lto,
      ),
    );
    const report = {
      schemaVersion: 1,
      recordedAt: new Date().toISOString(),
      gitRevision: commandVersion("git", ["rev-parse", "HEAD"]),
      linkedSuites: {
        fpSuite: "tools/bench/fp/run.mjs",
        fpWorkloads: "tools/bench/fp/workloads.json",
      },
      environment: {
        os: `${os.platform()} ${os.release()} ${os.arch()}`,
        cpu: os.cpus()[0]?.model ?? "unknown",
        cpuCount: os.cpus().length,
        goVersion: commandVersion("go", ["version"]),
        llvmOpt: optVer,
        llvmClang: clangVer,
        gogc: "100",
        runs: opts.runs,
        rangeOpt: opts.rangeOpt,
        profile: opts.profile,
        lto: opts.lto,
      },
      uncertaintyRule: manifest.uncertaintyRule,
      rows,
    };
    mkdirSync(path.dirname(opts.out), { recursive: true });
    writeFileSync(opts.out, `${JSON.stringify(report, null, 2)}\n`);
    console.log(formatMarkdownSummary(report));
    console.log(`\nRaw JSON report written to ${opts.out}`);
  } finally {
    rmSync(tmpDir, { recursive: true, force: true });
  }
}
