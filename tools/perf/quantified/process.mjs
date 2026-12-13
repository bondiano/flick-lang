// Process measurement, compiler invocation, and summary statistics helpers
// for the quantified constraint benchmark suite (#1982).
import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdirSync, readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

import { writeProjectFiles } from "./generate.mjs";
import { parseTimingsStderr } from "./inspect.mjs";

const here = path.dirname(fileURLToPath(import.meta.url));
export const root = path.resolve(here, "../../..");
export const BIN_EXT = process.platform === "win32" ? ".exe" : "";

/** Robust quantile summary matching `tools/perf/type-reduction/bench.mjs`. */
export function summarizeStats(values) {
  const finite = values.filter((v) => typeof v === "number" && Number.isFinite(v));
  if (finite.length === 0) return null;
  const sorted = [...finite].sort((a, b) => a - b);
  const quantile = (q) => {
    const idx = (sorted.length - 1) * q;
    const lo = Math.floor(idx);
    const hi = Math.ceil(idx);
    return lo === hi ? sorted[lo] : sorted[lo] + (sorted[hi] - sorted[lo]) * (idx - lo);
  };
  const q25 = quantile(0.25);
  const median = quantile(0.5);
  const q75 = quantile(0.75);
  const p95 = quantile(0.95);
  return {
    n: sorted.length,
    min: Number(sorted[0].toFixed(3)),
    q25: Number(q25.toFixed(3)),
    median: Number(median.toFixed(3)),
    q75: Number(q75.toFixed(3)),
    iqr: Number((q75 - q25).toFixed(3)),
    p95: Number(p95.toFixed(3)),
    max: Number(sorted.at(-1).toFixed(3)),
    raw: sorted.map((v) => Number(v.toFixed(3))),
  };
}

/** Scales hot-loop iteration count gently for deeper transformer stacks so deep runs finish quickly. */
export function iterationsForDepth(baseIterations, depth) {
  if (depth <= 2) return baseIterations;
  return Math.max(100, Math.round(baseIterations / (depth / 2)));
}

export function cmdOut(cmd, args) {
  try {
    return execFileSync(cmd, args, { encoding: "utf8", cwd: root }).trim();
  } catch {
    return "unknown";
  }
}

export function loadavg() {
  try {
    return readFileSync("/proc/loadavg", "utf8").split(" ").slice(0, 3).join(" ");
  } catch {
    return "unknown";
  }
}

export function sha256File(filePath) {
  try {
    return createHash("sha256").update(readFileSync(filePath)).digest("hex");
  } catch {
    return null;
  }
}

export function baseEnv(cacheDir) {
  return {
    ...process.env,
    FLICK_STD_PATH: path.join(root, "packages/std"),
    FLICK_BACKENDS_PATH: path.join(root, "backends"),
    FLICK_WASMTIME_CACHE_DIR: path.join(root, "target/tmp/wasmtime-cache"),
    XDG_CACHE_HOME: cacheDir,
    NO_COLOR: "1",
  };
}

const PY_MEASURE_SCRIPT = [
  "import json, resource, subprocess, sys, time",
  "t0 = time.perf_counter()",
  "r = subprocess.run(sys.argv[1:], capture_output=True, text=True)",
  "dt = (time.perf_counter() - t0) * 1000.0",
  "ru = resource.getrusage(resource.RUSAGE_CHILDREN)",
  "rss_mib = (ru.ru_maxrss / (1024.0 * 1024.0)) if sys.platform == 'darwin' else (ru.ru_maxrss / 1024.0)",
  "print(json.dumps({'status': r.returncode, 'wall_ms': dt, 'peak_rss_mib': round(rss_mib, 2), 'stdout': r.stdout, 'stderr': r.stderr}))",
].join("; ");

let hasPython3;
export function python3Available() {
  if (hasPython3 === undefined) {
    const probe = spawnSync("python3", ["--version"], { encoding: "utf8" });
    hasPython3 = probe.status === 0;
  }
  return hasPython3;
}

/**
 * Runs a child process and captures exit status, wall-clock ms, kernel peak RSS (MiB),
 * stdout, and stderr.
 */
export function runMeasuredProcess(command, args, { cwd, env, timeout = 300_000 }) {
  if (python3Available()) {
    const wrapped = spawnSync("python3", ["-c", PY_MEASURE_SCRIPT, command, ...args], {
      cwd,
      env,
      encoding: "utf8",
      maxBuffer: 64 * 1024 * 1024,
      timeout,
    });
    if (wrapped.error) throw wrapped.error;
    if (wrapped.status !== 0) {
      throw new Error(`python3 measurement wrapper failed (${wrapped.status}):\n${wrapped.stderr}`);
    }
    const parsed = JSON.parse(wrapped.stdout);
    return {
      status: parsed.status,
      wallMs: parsed.wall_ms,
      peakRssMiB: parsed.peak_rss_mib,
      stdout: parsed.stdout,
      stderr: parsed.stderr,
    };
  }
  const started = performance.now();
  const res = spawnSync(command, args, {
    cwd,
    env,
    encoding: "utf8",
    maxBuffer: 64 * 1024 * 1024,
    timeout,
  });
  if (res.error) throw res.error;
  return {
    status: res.status ?? 1,
    wallMs: performance.now() - started,
    peakRssMiB: null,
    stdout: res.stdout ?? "",
    stderr: res.stderr ?? "",
  };
}

/** Runs `flick check --timings --diagnostics json --color never --offline` on `projectDir`. */
export function runCheckOnce(flick, projectDir, cacheDir) {
  const res = runMeasuredProcess(
    flick,
    ["check", "--timings", "--diagnostics", "json", "--color", "never", "--offline"],
    { cwd: projectDir, env: baseEnv(cacheDir) },
  );
  const parsed = parseTimingsStderr(res.stderr);
  return { ...res, parsed };
}

/** Runs `flick build` with `--timings --diagnostics json` for `target` and `profile`. */
export function runBuildOnce(flick, projectDir, cacheDir, { target, profile, outDir, emitIr = false }) {
  const args = [
    "build",
    "--profile",
    profile,
    "--out-dir",
    outDir,
    "--timings",
    "--diagnostics",
    "json",
    "--color",
    "never",
    "--offline",
  ];
  if (target === "js-rt") {
    args.push("--target", "js", "--runtime", "rt");
  } else if (target === "js-effect") {
    args.push("--target", "js", "--runtime", "effect");
  } else if (target === "go") {
    args.push("--target", "go");
  } else if (target === "vm") {
    args.push("--target", "vm");
  } else if (target === "wasm") {
    // `flick.toml` already selects `environment = "wasm/node"`.
  } else {
    throw new Error(`unknown target: ${target}`);
  }
  if (emitIr) args.push("--emit-ir", "json");

  const res = runMeasuredProcess(flick, args, {
    cwd: projectDir,
    env: baseEnv(cacheDir),
  });
  const parsed = parseTimingsStderr(res.stderr);
  return { ...res, parsed };
}

/** Runs `flick inspect --target go --emit output --profile <profile> Bench.Checkout` when supported. */
export function inspectGoSource(flick, projectDir, cacheDir, profile) {
  const res = spawnSync(
    flick,
    ["inspect", "--target", "go", "--emit", "output", "--profile", profile, "--offline", "Bench.Checkout"],
    {
      cwd: projectDir,
      env: baseEnv(cacheDir),
      encoding: "utf8",
      maxBuffer: 64 * 1024 * 1024,
    },
  );
  if (res.status !== 0) return null;
  return res.stdout;
}

/** Ensures a reusable prewarmed stdlib XDG cache exists (outside project-specific caches). */
export function prewarmStdlibCache(flick, workDir) {
  const stdCache = path.join(workDir, "std-cache");
  mkdirSync(stdCache, { recursive: true });
  const seed = writeProjectFiles(path.join(workDir, "std-seed"), {
    "flick.toml": 'schema-version = 1\n[project]\nkind = "lib"\nsource-dir = "src"\n',
    "src/Seed.fl": "module Seed exposing (ok)\nok : Int\nlet ok = 1\n",
  });
  const res = runCheckOnce(flick, seed, stdCache);
  assert.equal(res.status, 0, `stdlib prewarm failed:\n${res.stderr}`);
  return stdCache;
}
