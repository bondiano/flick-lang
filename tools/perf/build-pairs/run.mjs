// Paired build-speed benchmark runner: `flick build --target native` vs `go build` (#2547).
//
// Usage:
//   node tools/perf/build-pairs/run.mjs --flick target/release/flick \
//     [--out target/build-pairs.jsonl] [--rounds 3] [--profile release] \
//     [--workloads small,wide,deep,generics-effects,scale-100k | --only small,wide] \
//     [--scenarios cold,warm-deps,noop,comment,body,signature-effect,dep-edit] \
//     [--jobs 4] [--scale-lines 100000]
import assert from "node:assert/strict";
import { spawn, spawnSync } from "node:child_process";
import { cpSync, existsSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { parseArgs } from "node:util";
import {
  buildFlickNative,
  buildGoNative,
  cleanDir,
  commandVersion,
  findOsTime,
  resolveCleanPath,
  sha256File,
  writeFiles,
} from "./measure.mjs";
import { buildReport, formatMarkdownReport } from "./report.mjs";
import { ALL_SCENARIOS, ALL_WORKLOADS, createWorkload } from "./workloads.mjs";

const here = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(here, "../../..");

export function makeLaneEnv(baseEnv, lane, cacheDir, jobs, wasmtimeSeed) {
  const env = {
    ...baseEnv,
    PATH: resolveCleanPath(baseEnv.PATH),
    GOMAXPROCS: String(jobs),
    RAYON_NUM_THREADS: String(jobs),
    FLICK_MAX_JOBS: String(jobs),
  };
  if (lane === "flick") {
    env.XDG_CACHE_HOME = path.join(cacheDir, "xdg");
    env.FLICK_STD_PATH = path.join(repoRoot, "packages", "std");
    env.FLICK_BACKENDS_PATH = path.join(repoRoot, "backends");
    env.FLICK_WASMTIME_CACHE_DIR = wasmtimeSeed ?? path.join(cacheDir, "wasmtime");
    mkdirSync(env.XDG_CACHE_HOME, { recursive: true });
    mkdirSync(env.FLICK_WASMTIME_CACHE_DIR, { recursive: true });
  } else {
    env.GOCACHE = path.join(cacheDir, "gocache");
    env.GOMODCACHE = path.join(cacheDir, "gomodcache");
    env.GOPATH = path.join(cacheDir, "gopath");
    mkdirSync(env.GOCACHE, { recursive: true });
    mkdirSync(env.GOMODCACHE, { recursive: true });
  }
  return env;
}

function runLaneBuild(lane, cfg) {
  if (lane === "flick") return buildFlickNative(cfg);
  return buildGoNative(cfg);
}

/**
 * Executes one paired `(workload, scenario)` for a single round in alternating
 * order with strictly isolated caches and outside-timer clean verification.
 */
function startFlickSession(flickBin, socketPath, env) {
  const child = spawn(
    flickBin,
    ["session", "serve", "--socket", socketPath, "--idle-secs", "300", "--max-projects", "16"],
    { env, stdio: "ignore" },
  );
  const deadline = Date.now() + 15_000;
  const buf = new Int32Array(new SharedArrayBuffer(4));
  while (Date.now() < deadline) {
    if (existsSync(socketPath)) return child;
    Atomics.wait(buf, 0, 0, 20);
  }
  child.kill("SIGTERM");
  throw new Error(`flick session did not bind socket ${socketPath}`);
}

function stopFlickSession(flickBin, socketPath, env, child) {
  try {
    spawnSync(flickBin, ["session", "stop", "--socket", socketPath], {
      env,
      stdio: "ignore",
      timeout: 5_000,
    });
  } catch {
    // ignore
  }
  try {
    child.kill("SIGTERM");
    child.unref();
  } catch {
    // ignore
  }
}

export function runScenarioPair({
  workload,
  scenario,
  round,
  order,
  flickBin,
  profile,
  jobs,
  osTime,
  scratchRoot,
  wasmtimeSeed,
  goStdSeed,
  sessionMode = "oneshot",
}) {
  const results = [];
  for (const lane of order) {
    const sampleRoot = mkdtempSync(path.join(scratchRoot, `${workload.name}-${scenario}-${lane}-r${round}-`));
    const projDir = path.join(sampleRoot, "proj");
    const cacheDir = path.join(sampleRoot, "cache");
    mkdirSync(projDir, { recursive: true });
    mkdirSync(cacheDir, { recursive: true });

    const baseFiles = lane === "flick" ? workload.flick.base : workload.go.base;
    writeFiles(projDir, baseFiles);

    const cacheState = scenario === "cold" ? "empty" : scenario === "warm-deps" ? "warm-deps" : "warm-full";
    const env = makeLaneEnv(
      process.env,
      lane,
      cacheDir,
      jobs,
      scenario === "cold" ? null : wasmtimeSeed,
    );
    let sessionChild = null;
    let sessionSocket = null;
    if (lane === "flick" && sessionMode === "persistent" && scenario !== "cold") {
      sessionSocket = path.join(sampleRoot, "flick-session.sock");
      sessionChild = startFlickSession(flickBin, sessionSocket, env);
      env.FLICK_SESSION = sessionSocket;
    }

    if (scenario !== "cold" && lane === "go" && goStdSeed) {
      cpSync(goStdSeed, env.GOCACHE, { recursive: true });
    }

    let expected = workload.expectedBase;
    const baseCfg = {
      flickBin,
      projectDir: projDir,
      pkg: workload.go.pkg,
      profile,
      jobs,
      env,
      osTime,
    };

    // Setup outside the timed interval for warm-deps and incremental edit scenarios.
    let setupOk = true;
    let setupError = null;
    let setupStatus = "ok";

    if (scenario === "warm-deps") {
      // Pre-warm dependencies + compiler caches by building once, then clearing only app outputs.
      const warm = runLaneBuild(lane, { ...baseCfg, expectedStdout: workload.expectedBase });
      if (warm.status !== "ok") {
        setupOk = false;
        setupStatus = warm.status;
        setupError = `warm-deps setup failed: ${warm.reason}`;
      } else {
        cleanDir(path.join(projDir, "dist"));
        if (lane === "flick") {
          rmSync(path.join(projDir, ".flick", "cache"), { recursive: true, force: true });
        } else {
          // Keep Go stdlib/dep cache warm while invalidating main package output.
          writeFiles(projDir, {
            "cmd/app/main.go": baseFiles["cmd/app/main.go"] + "// clean app build\n",
          });
        }
      }
    } else if (scenario !== "cold") {
      // Pre-warm full build before applying the incremental edit (or noop).
      const warm = runLaneBuild(lane, { ...baseCfg, expectedStdout: workload.expectedBase });
      if (warm.status !== "ok") {
        setupOk = false;
        setupStatus = warm.status;
        setupError = `pre-edit warmup failed: ${warm.reason}`;
      } else if (scenario !== "noop") {
        const editSpec = workload.edits[scenario];
        assert.ok(editSpec, `workload ${workload.name} missing edit scenario ${scenario}`);
        writeFiles(projDir, editSpec[lane]);
        expected = editSpec.expected;
      }
    }

    let sample;
    if (!setupOk) {
      sample = {
        type: "sample",
        workload: workload.name,
        scenario,
        sessionMode: scenario === "cold" ? "oneshot" : sessionMode,
        cacheState,
        round,
        order,
        lane,
        jobs,
        profile,
        status: setupStatus,
        reason: setupError,
        wallMs: null,
        cpuMs: null,
        userMs: null,
        sysMs: null,
        peakRssBytes: null,
        ioInputs: null,
        ioOutputs: null,
        artifactSha256: null,
        artifactBytes: 0,
        matchesCleanHash: null,
        work: null,
        command: null,
      };
    } else {
      // Timed build!
      const measured = runLaneBuild(lane, { ...baseCfg, expectedStdout: expected });

      // Outside the timer: for real incremental edits, verify against an independent clean build!
      let matchesCleanHash = null;
      let finalStatus = measured.status;
      let finalReason = measured.reason;
      if (finalStatus === "ok" && (scenario === "body" || scenario === "comment" || scenario === "dep-edit")) {
        const cleanRoot = path.join(sampleRoot, "clean-oracle");
        const cleanProj = path.join(cleanRoot, "proj");
        const cleanCache = path.join(cleanRoot, "cache");
        mkdirSync(cleanProj, { recursive: true });
        mkdirSync(cleanCache, { recursive: true });
        const finalFiles =
          scenario === "noop" ? baseFiles : { ...baseFiles, ...workload.edits[scenario][lane] };
        writeFiles(cleanProj, finalFiles);
        const cleanEnv = makeLaneEnv(process.env, lane, cleanCache, jobs, wasmtimeSeed);
        const oracle = runLaneBuild(lane, {
          ...baseCfg,
          projectDir: cleanProj,
          env: cleanEnv,
          expectedStdout: expected,
        });
        if (oracle.status !== "ok") {
          finalStatus = "invalid";
          finalReason = `clean oracle build failed: ${oracle.reason}`;
        } else if (oracle.validation.stdout !== measured.validation.stdout) {
          finalStatus = "invalid";
          finalReason = `rebuilt stdout ${measured.validation.stdout} != clean oracle ${oracle.validation.stdout}`;
        } else {
          matchesCleanHash = oracle.validation.artifactSha256 === measured.validation.artifactSha256;
        }
      }

      sample = {
        type: "sample",
        workload: workload.name,
        scenario,
        sessionMode: scenario === "cold" ? "oneshot" : sessionMode,
        cacheState,
        round,
        order,
        lane,
        jobs,
        profile,
        status: finalStatus,
        reason: finalReason,
        wallMs: measured.timed.wallMs,
        cpuMs: measured.timed.cpuMs,
        userMs: measured.timed.userMs,
        sysMs: measured.timed.sysMs,
        peakRssBytes: measured.timed.peakRssBytes,
        ioInputs: measured.timed.ioInputs,
        ioOutputs: measured.timed.ioOutputs,
        artifactSha256: measured.validation?.artifactSha256 ?? null,
        artifactBytes: measured.validation?.artifactBytes ?? 0,
        matchesCleanHash,
        work: measured.work,
        command: measured.timed.command,
      };
    }
    results.push(sample);
    if (sessionChild && sessionSocket) {
      stopFlickSession(flickBin, sessionSocket, env, sessionChild);
    }
    rmSync(sampleRoot, { recursive: true, force: true });
  }
  return results;
}

export function runSuite(options) {
  const {
    flickBin,
    workloads = ALL_WORKLOADS,
    scenarios = ALL_SCENARIOS,
    rounds = 3,
    profile = "release",
    jobs = Math.min(4, os.cpus().length),
    wideCount = 32,
    deepDepth = 20,
    scaleLines = 100_000,
    sessionMode = "oneshot",
    outFile = null,
    reproduceCommand = null,
  } = options;

  const osTime = findOsTime();
  const scratchRoot = mkdtempSync(path.join(os.tmpdir(), "flick-build-pairs-"));
  const records = [];
  try {
    // Prepare isolated pre-warmed seeds outside all timed windows.
    const wasmtimeSeed = path.join(scratchRoot, "seed-wasmtime");
    const goStdSeed = path.join(scratchRoot, "seed-gocache");
    mkdirSync(wasmtimeSeed, { recursive: true });
    mkdirSync(goStdSeed, { recursive: true });

    const seedProj = path.join(scratchRoot, "seed-go-proj");
    writeFiles(seedProj, {
      "go.mod": "module example.com/seed\n\ngo 1.22\n",
      "main.go": 'package main\n\nimport "fmt"\n\nfunc main() { fmt.Println(1) }\n',
    });
    const seedGoEnv = { ...process.env, GOCACHE: goStdSeed };
    buildGoNative({
      projectDir: seedProj,
      pkg: ".",
      profile,
      jobs,
      env: seedGoEnv,
      osTime: null,
      expectedStdout: "1",
    });

    const builtWorkloads = workloads.map((name) =>
      createWorkload(name, { wideCount, deepDepth, scaleLines }),
    );
    const envRecord = {
      type: "environment",
      schema: 1,
      started: new Date().toISOString(),
      platform: process.platform,
      osRelease: os.release(),
      arch: process.arch,
      cpu: os.cpus()[0]?.model ?? null,
      logicalCpus: os.cpus().length,
      memoryBytes: os.totalmem(),
      jobs,
      profile,
      osCachePolicy: "warm-page-cache (unprivileged host; no root drop_caches)",
      osTimer: osTime ? `${osTime.kind}:${osTime.bin}` : "node-hrtime-only",
      flickBin: path.resolve(flickBin),
      flickSha256: sha256File(flickBin),
      goVersion: commandVersion("go", ["version"]),
      clangVersion: commandVersion("clang", ["--version"]),
      optVersion: commandVersion("opt", ["--version"]),
      llcVersion: commandVersion("llc", ["--version"]),
      rounds,
      workloads: builtWorkloads.map((w) => ({
        name: w.name,
        description: w.description,
        stats: w.stats,
      })),
      scenarios,
      reproduceCommand,
    };
    records.push(envRecord);

    for (let round = 1; round <= rounds; round++) {
      for (const [wi, workload] of builtWorkloads.entries()) {
        for (const [si, scenario] of scenarios.entries()) {
          const order = (round + wi + si) % 2 === 1 ? ["flick", "go"] : ["go", "flick"];
          const pair = runScenarioPair({
            workload,
            scenario,
            round,
            order,
            flickBin: path.resolve(flickBin),
            profile,
            jobs,
            osTime,
            scratchRoot,
            wasmtimeSeed,
            goStdSeed,
            sessionMode,
          });
          records.push(...pair);
        }
      }
    }

    if (outFile) {
      mkdirSync(path.dirname(path.resolve(outFile)), { recursive: true });
      writeFileSync(outFile, records.map((r) => JSON.stringify(r)).join("\n") + "\n");
    }
    return { records, report: buildReport(records) };
  } finally {
    rmSync(scratchRoot, { recursive: true, force: true });
  }
}

function main() {
  const { values } = parseArgs({
    options: {
      flick: { type: "string", default: path.join(repoRoot, "target/release/flick") },
      out: { type: "string", default: path.join(repoRoot, "target/build-pairs.jsonl") },
      rounds: { type: "string", default: "3" },
      profile: { type: "string", default: "release" },
      jobs: { type: "string", default: String(Math.min(4, os.cpus().length)) },
      workloads: { type: "string", default: ALL_WORKLOADS.join(",") },
      only: { type: "string" },
      scenarios: { type: "string", default: ALL_SCENARIOS.join(",") },
      "wide-count": { type: "string", default: "32" },
      "deep-depth": { type: "string", default: "20" },
      "scale-lines": { type: "string", default: "100000" },
      session: { type: "string", default: "oneshot" },
    },
  });
  const workloads = (values.only ?? values.workloads).split(",").filter(Boolean);
  const scenarios = values.scenarios.split(",").filter(Boolean);
  const rounds = Number(values.rounds);
  const jobs = Number(values.jobs);
  assert.ok(Number.isInteger(rounds) && rounds >= 1, "--rounds must be >= 1");
  assert.ok(Number.isInteger(jobs) && jobs >= 1, "--jobs must be >= 1");
  assert.ok(values.session === "oneshot" || values.session === "persistent", "--session must be oneshot or persistent");
  const reproduceCommand = `node tools/perf/build-pairs/run.mjs ${process.argv.slice(2).join(" ")}`.trim();
  const { report } = runSuite({
    flickBin: values.flick,
    outFile: values.out,
    rounds,
    profile: values.profile,
    jobs,
    workloads,
    scenarios,
    wideCount: Number(values["wide-count"]),
    deepDepth: Number(values["deep-depth"]),
    scaleLines: Number(values["scale-lines"]),
    sessionMode: values.session,
    reproduceCommand,
  });
  console.log(formatMarkdownReport(report));
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  main();
}
