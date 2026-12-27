// Backend execution lanes, Wasm Perceus probes, low-level controls, `--no-opt`
// verification, and negative-fixture checks for the FP benchmark suite (#2548).
import { execFileSync, spawnSync } from "node:child_process";
import { existsSync, mkdirSync, readFileSync, rmSync, statSync } from "node:fs";
import path from "node:path";
import { performance } from "node:perf_hooks";

import { verifyNegativeFixture, verifySemanticOutput } from "./audit.mjs";
import { analyzeLlvmIr, parseTimingsJson, summarizeSamples } from "./metrics.mjs";
import { runWasmProfileLane } from "./wasm_lane.mjs";

const binExt = process.platform === "win32" ? ".exe" : "";

export function commandVersion(cmd, args) {
  const res = spawnSync(cmd, args, { encoding: "utf8" });
  if (res.error || res.status !== 0) return null;
  return (res.stdout || res.stderr || "").trim().split("\n")[0] ?? null;
}

export function buildRusageHelper(repoRoot, tmpDir) {
  const bin = path.join(tmpDir, `rusage${binExt}`);
  execFileSync("go", ["build", "-o", bin, "."], {
    cwd: path.join(repoRoot, "tools/bench/rusage"),
    stdio: ["ignore", "pipe", "pipe"],
  });
  return bin;
}

function firstDiagnosticLine(text) {
  const lines = String(text || "").split("\n").map((l) => l.trim()).filter(Boolean);
  return lines.find((l) => /error\[FLICK-|FLICK-[A-Z]\d+/.test(l)) ?? lines[0] ?? "unknown error";
}

function findGnuTime() {
  for (const cand of ["/run/current-system/sw/bin/time", "/usr/bin/time", "time"]) {
    const res = spawnSync(cand, ["-f", "RSS=%M", "true"], { encoding: "utf8" });
    if (!res.error && res.status === 0 && /RSS=\d+/.test(`${res.stderr}\n${res.stdout}`)) {
      return cand;
    }
  }
  return null;
}

const gnuTimeBin = findGnuTime();

function measureCompile(workDir, label, cmd, args, cwd, env) {
  const t0 = performance.now();
  const metricFile = path.join(workDir, `.time-${label}.txt`);
  let res;
  if (gnuTimeBin) {
    res = spawnSync(gnuTimeBin, ["-o", metricFile, "-f", "USER=%U SYS=%S RSS=%M", cmd, ...args], {
      cwd,
      env,
      encoding: "utf8",
      maxBuffer: 32 << 20,
    });
  } else {
    res = spawnSync(cmd, args, { cwd, env, encoding: "utf8", maxBuffer: 32 << 20 });
  }
  const wallMs = performance.now() - t0;
  let cpuMs = null;
  let compilerMaxRssKb = null;
  if (existsSync(metricFile)) {
    const raw = readFileSync(metricFile, "utf8");
    rmSync(metricFile, { force: true });
    const m = raw.match(/USER=([\d.]+)\s+SYS=([\d.]+)\s+RSS=(\d+)/);
    if (m) {
      cpuMs = (Number.parseFloat(m[1]) + Number.parseFloat(m[2])) * 1000;
      compilerMaxRssKb = Number.parseInt(m[3], 10);
    }
  }
  if (res.status !== 0) {
    return { ok: false, wallMs, cpuMs, compilerMaxRssKb, stderr: (res.stderr || res.stdout || "").trim() };
  }
  return { ok: true, wallMs, cpuMs, compilerMaxRssKb, stderr: res.stderr || "" };
}

function runTimedExec(rusageBin, cmdArgs, runs, env) {
  const out = execFileSync(
    rusageBin,
    ["--runs", String(runs), "--gogc", "100", "--", ...cmdArgs],
    { env, encoding: "utf8", maxBuffer: 32 << 20 },
  );
  const stats = JSON.parse(out);
  const tails = summarizeSamples(stats.wallSamplesMs ?? [stats.wallMedianMs]);
  return { stats, tails };
}

function flickBuildArgs(filePath, projectPath, target, profile, outDir, tools = []) {
  const args = ["build"];
  if (projectPath) args.push("--project", projectPath);
  args.push(filePath, "--target", target, "--profile", profile, "--out-dir", outDir);
  if (!projectPath) {
    for (const tool of tools) args.push("--allow-tool", tool);
  }
  return args;
}

function collectCompilerWork(flickBin, filePath, projectPath, repoRoot, env) {
  const args = ["check"];
  if (projectPath) args.push("--project", projectPath);
  args.push(filePath, "--timings", "--diagnostics", "json");
  const res = spawnSync(flickBin, args, { cwd: repoRoot, env, encoding: "utf8", maxBuffer: 16 << 20 });
  if (res.status !== 0) {
    throw new Error(`flick check failed on ${filePath}:\n${res.stderr || res.stdout}`);
  }
  return parseTimingsJson(res.stderr);
}

function runControlLanes({ workload, fpDir, workDir, flickBin, rusageBin, repoRoot, runs, env, hasNativeTools }) {
  if (!workload.control) return null;
  const ctrlFile = path.join(fpDir, workload.control);
  const out = {};

  const goOut = path.join(workDir, "ctrl-go");
  const goBuild = measureCompile(
    workDir,
    "ctrl-go",
    flickBin,
    flickBuildArgs(ctrlFile, null, "go", "release", goOut, ["go"]),
    repoRoot,
    env,
  );
  if (goBuild.ok) {
    const exe = path.join(goOut, `flick-main${binExt}`);
    const { stats, tails } = runTimedExec(rusageBin, [exe], runs, env);
    verifySemanticOutput(workload, "control:flickGo", stats.stdout);
    out.flickGo = { status: "passed", compile: goBuild, artifactBytes: statSync(exe).size, run: stats, tails };
  } else {
    out.flickGo = { status: "failed", reason: firstDiagnosticLine(goBuild.stderr) };
  }

  if (hasNativeTools) {
    const natOut = path.join(workDir, "ctrl-native");
    const natBuild = measureCompile(
      workDir,
      "ctrl-native",
      flickBin,
      flickBuildArgs(ctrlFile, null, "native", "release", natOut, ["opt", "llc", "clang"]),
      repoRoot,
      env,
    );
    if (natBuild.ok) {
      const exe = path.join(natOut, `app${binExt}`);
      const { stats, tails } = runTimedExec(rusageBin, [exe], runs, env);
      verifySemanticOutput(workload, "control:llvmNative", stats.stdout);
      out.llvmNative = { status: "passed", compile: natBuild, artifactBytes: statSync(exe).size, run: stats, tails };
    } else {
      out.llvmNative = { status: "unsupported", reason: firstDiagnosticLine(natBuild.stderr) };
    }
  }
  return out;
}

function runNoOptCheck({ workload, flickFile, projectPath, workDir, flickBin, rusageBin, repoRoot, env, hasNativeTools }) {
  const checked = {};
  const vmOut = path.join(workDir, "noopt-vm");
  const vmBuild = measureCompile(
    workDir,
    "noopt-vm",
    flickBin,
    flickBuildArgs(flickFile, projectPath, "vm", "debug", vmOut),
    repoRoot,
    env,
  );
  if (!vmBuild.ok) {
    throw new Error(`${workload.name} [--no-opt vm]: debug build failed:\n${vmBuild.stderr}`);
  }
  const vmImg = path.join(vmOut, "main.fvm");
  const vmRun = runTimedExec(rusageBin, [flickBin, "run", "--target", "vm", "--vm-tier", "reference", vmImg], 1, env);
  verifySemanticOutput(workload, "noOpt:vmReference", vmRun.stats.stdout);
  checked.vmReference = { status: "passed", wallMs: vmRun.stats.wallMedianMs };

  const goOut = path.join(workDir, "noopt-go");
  const goBuild = measureCompile(
    workDir,
    "noopt-go",
    flickBin,
    flickBuildArgs(flickFile, projectPath, "go", "debug", goOut, ["go"]),
    repoRoot,
    env,
  );
  if (!goBuild.ok) {
    throw new Error(`${workload.name} [--no-opt go]: debug build failed:\n${goBuild.stderr}`);
  }
  const goExe = path.join(goOut, `flick-main${binExt}`);
  const goRun = runTimedExec(rusageBin, [goExe], 1, env);
  verifySemanticOutput(workload, "noOpt:flickGo", goRun.stats.stdout);
  checked.flickGo = { status: "passed", wallMs: goRun.stats.wallMedianMs };

  if (hasNativeTools && !workload.expectedNativeGap) {
    const natOut = path.join(workDir, "noopt-native");
    const natBuild = measureCompile(
      workDir,
      "noopt-native",
      flickBin,
      flickBuildArgs(flickFile, projectPath, "native", "debug", natOut, ["opt", "llc", "clang"]),
      repoRoot,
      env,
    );
    if (!natBuild.ok) {
      throw new Error(`${workload.name} [--no-opt native]: debug build failed:\n${natBuild.stderr}`);
    }
    const natExe = path.join(natOut, `app${binExt}`);
    const natRun = runTimedExec(rusageBin, [natExe], 1, env);
    verifySemanticOutput(workload, "noOpt:llvmNative", natRun.stats.stdout);
    checked.llvmNative = { status: "passed", wallMs: natRun.stats.wallMedianMs };
  }
  return { status: "passed", profile: "debug", lanes: checked };
}

/** Executes all benchmark & semantic lanes for one workload. */
export function runWorkloadSuite({
  workload,
  fpDir,
  repoRoot,
  flickBin,
  rusageBin,
  tmpDir,
  runs,
  env,
  hasNativeTools,
  hasWasmTools,
  noOpt,
  skipWasm,
}) {
  const workDir = path.join(tmpDir, workload.name);
  mkdirSync(workDir, { recursive: true });
  const flickFile = path.join(fpDir, workload.flick);
  const projectPath = workload.project ? path.join(fpDir, workload.project) : null;
  const goSrcDir = path.join(fpDir, workload.goDir);
  const sourceText = readFileSync(flickFile, "utf8");

  const compilerWork = collectCompilerWork(flickBin, flickFile, projectPath, repoRoot, env);

  // 1. Manual Go baseline.
  const manualGoBin = path.join(workDir, `manual-go${binExt}`);
  const manualBuild = measureCompile(workDir, "manual-go", "go", ["build", "-o", manualGoBin, "."], goSrcDir, env);
  if (!manualBuild.ok) {
    throw new Error(`${workload.name}: manual Go build failed:\n${manualBuild.stderr}`);
  }
  const manualExec = runTimedExec(rusageBin, [manualGoBin], runs, env);
  verifySemanticOutput(workload, "manualGo", manualExec.stats.stdout);
  const manualGoLane = {
    status: "passed",
    compile: manualBuild,
    artifactBytes: statSync(manualGoBin).size,
    run: manualExec.stats,
    tails: manualExec.tails,
  };

  // 2. Flick -> Go.
  const flickGoOut = path.join(workDir, "flick-go");
  const flickGoBuild = measureCompile(
    workDir,
    "flick-go",
    flickBin,
    flickBuildArgs(flickFile, projectPath, "go", "release", flickGoOut, ["go"]),
    repoRoot,
    env,
  );
  if (!flickGoBuild.ok) {
    throw new Error(`${workload.name}: Flick->Go build failed:\n${flickGoBuild.stderr}`);
  }
  const flickGoBin = path.join(flickGoOut, `flick-main${binExt}`);
  const flickGoExec = runTimedExec(rusageBin, [flickGoBin], runs, env);
  verifySemanticOutput(workload, "flickGo", flickGoExec.stats.stdout);
  const flickGoLane = {
    status: "passed",
    compile: flickGoBuild,
    artifactBytes: statSync(flickGoBin).size,
    run: flickGoExec.stats,
    tails: flickGoExec.tails,
  };

  // 3. VM Reference + VM Engine (accel off & on).
  const vmOut = path.join(workDir, "flick-vm");
  const vmBuild = measureCompile(
    workDir,
    "flick-vm",
    flickBin,
    flickBuildArgs(flickFile, projectPath, "vm", "release", vmOut),
    repoRoot,
    env,
  );
  if (!vmBuild.ok) {
    throw new Error(`${workload.name}: VM build failed:\n${vmBuild.stderr}`);
  }
  const vmImg = path.join(vmOut, "main.fvm");
  const vmImgBytes = statSync(vmImg).size;
  const vmRefExec = runTimedExec(rusageBin, [flickBin, "run", "--target", "vm", "--vm-tier", "reference", vmImg], 1, env);
  verifySemanticOutput(workload, "vmReference", vmRefExec.stats.stdout);
  const vmOffExec = runTimedExec(
    rusageBin,
    [flickBin, "run", "--target", "vm", "--vm-tier", "engine", "--native", "off", vmImg],
    1,
    env,
  );
  verifySemanticOutput(workload, "vmEngineOff", vmOffExec.stats.stdout);
  const vmOnExec = runTimedExec(
    rusageBin,
    [flickBin, "run", "--target", "vm", "--vm-tier", "engine", "--native", "on", vmImg],
    Math.min(runs, 3),
    env,
  );
  verifySemanticOutput(workload, "vmEngineOn", vmOnExec.stats.stdout);

  // 4. Flick -> Native (x86_64).
  let llvmNativeLane;
  if (!hasNativeTools) {
    llvmNativeLane = { status: "unavailable", reason: "opt/llc/clang not found on PATH" };
  } else {
    const natOut = path.join(workDir, "flick-native");
    const natBuild = measureCompile(
      workDir,
      "flick-native",
      flickBin,
      flickBuildArgs(flickFile, projectPath, "native", "release", natOut, ["opt", "llc", "clang"]),
      repoRoot,
      env,
    );
    if (!natBuild.ok) {
      const reason = firstDiagnosticLine(natBuild.stderr);
      if (workload.expectedNativeGap) {
        llvmNativeLane = { status: "unsupported", reason, documentedGap: workload.expectedNativeGap };
      } else {
        throw new Error(`${workload.name}: Flick->Native unexpectedly failed:\n${natBuild.stderr}`);
      }
    } else {
      const natExe = path.join(natOut, `app${binExt}`);
      const natExec = runTimedExec(rusageBin, [natExe], runs, env);
      verifySemanticOutput(workload, "llvmNative", natExec.stats.stdout);
      let irStats = null;
      const irOut = path.join(workDir, "flick-native-ir");
      const irArgs = flickBuildArgs(flickFile, projectPath, "native", "release", irOut);
      irArgs.push("--ir-only");
      const irRes = spawnSync(flickBin, irArgs, { cwd: repoRoot, env, encoding: "utf8", maxBuffer: 16 << 20 });
      const llPath = path.join(irOut, "module.ll");
      if (irRes.status === 0 && existsSync(llPath)) {
        irStats = analyzeLlvmIr(readFileSync(llPath, "utf8"));
      }
      llvmNativeLane = {
        status: "passed",
        compile: natBuild,
        artifactBytes: statSync(natExe).size,
        run: natExec.stats,
        tails: natExec.tails,
        irStats,
      };
    }
  }

  // 5. Wasm profiles (`flick/wasm` wasm/node and `flick/native` wasm32-node).
  const directWasmLane = skipWasm
    ? { status: "skipped", reason: "--skip-wasm enabled" }
    : runWasmProfileLane({ kind: "directWasm", workload, sourceText, flickBin, workDir, repoRoot, runs, env, hasWasmTools });
  const llvmWasm32Lane = skipWasm
    ? { status: "skipped", reason: "--skip-wasm enabled" }
    : runWasmProfileLane({ kind: "llvmWasm32", workload, sourceText, flickBin, workDir, repoRoot, runs, env, hasWasmTools });

  // 6. Optional low-level Flick control (quantifies abstraction cost only).
  const control = runControlLanes({ workload, fpDir, workDir, flickBin, rusageBin, repoRoot, runs, env, hasNativeTools });

  // 7. Optional `--no-opt` usability check (`--profile debug`).
  const noOptResult = noOpt
    ? runNoOptCheck({ workload, flickFile, projectPath, workDir, flickBin, rusageBin, repoRoot, env, hasNativeTools })
    : null;

  return {
    name: workload.name,
    category: workload.category,
    title: workload.title,
    sourcePath: `tools/bench/fp/${workload.flick}`,
    source: sourceText,
    inputSize: workload.inputSize,
    effectRow: workload.effectRow,
    expectedStdout: workload.expectedStdout,
    compilerWork,
    lanes: {
      manualGo: manualGoLane,
      flickGo: flickGoLane,
      vmReference: { status: "passed", compile: vmBuild, artifactBytes: vmImgBytes, run: vmRefExec.stats, tails: vmRefExec.tails },
      vmEngineOff: { status: "passed", compile: vmBuild, artifactBytes: vmImgBytes, run: vmOffExec.stats, tails: vmOffExec.tails },
      vmEngineOn: { status: "passed", compile: vmBuild, artifactBytes: vmImgBytes, run: vmOnExec.stats, tails: vmOnExec.tails },
      llvmNative: llvmNativeLane,
      directWasm: directWasmLane,
      llvmWasm32: llvmWasm32Lane,
    },
    control,
    noOpt: noOptResult,
  };
}

/** Verifies all 4 negative Flick fixtures are rejected with pinned diagnostic codes. */
export function runNegativeChecks(flickBin, manifest, fpDir, repoRoot, env) {
  return manifest.negativeFixtures.map((fixture) => {
    const filePath = path.join(fpDir, fixture.file);
    const res = spawnSync(flickBin, ["check", filePath, "--diagnostics", "json"], {
      cwd: repoRoot,
      env,
      encoding: "utf8",
      maxBuffer: 8 << 20,
    });
    const diagnostics = [];
    for (const line of `${res.stderr}\n${res.stdout}`.split("\n")) {
      const t = line.trim();
      if (!t.startsWith("{")) continue;
      try {
        const obj = JSON.parse(t);
        if (obj.type === "diagnostic" && obj.code) diagnostics.push(obj);
      } catch {
        // Ignore non-JSON lines.
      }
    }
    const verified = verifyNegativeFixture(fixture, res.status ?? 0, diagnostics);
    return {
      name: fixture.name,
      file: `tools/bench/fp/${fixture.file}`,
      expectedCodes: fixture.expectedCodes,
      observedCodes: verified.observedCodes,
      ok: verified.ok,
    };
  });
}
