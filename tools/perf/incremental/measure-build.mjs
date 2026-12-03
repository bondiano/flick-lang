// Each invocation is a fresh compiler process. Compiler traces count work independently
// of the OS timer. The output comparison and disk inventory run outside the timer.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { execFile, spawnSync } from "node:child_process";
import { existsSync, readFileSync, readdirSync, statSync } from "node:fs";
import path from "node:path";

function files(directory, relative = "") {
  if (!existsSync(directory)) return [];
  return readdirSync(path.join(directory, relative), { withFileTypes: true })
    .sort((a, b) => a.name < b.name ? -1 : a.name > b.name ? 1 : 0)
    .flatMap((entry) => {
      const file = path.join(relative, entry.name);
      return entry.isDirectory() ? files(directory, file) : entry.isFile() ? [file] : [];
    });
}

// A digest of deterministic paths and payloads, with both boundaries framed.
function artifactHash(directory) {
  const members = files(directory);
  assert.ok(members.length > 0, "a successful build published artifacts");
  const digests = members.map((file) => [
    file.split(path.sep).join("/"),
    createHash("sha256").update(readFileSync(path.join(directory, file))).digest("hex"),
  ]);
  return createHash("sha256").update(JSON.stringify(digests)).digest("hex");
}

export function diskUsage(project, cacheHome, packageStore, sourcePackage) {
  let entries = 0, bytes = 0, indexBytes = 0;
  const dirs = [path.join(project, ".flick"), path.join(cacheHome, "flick")];
  if (packageStore) dirs.push(packageStore);
  for (const dir of dirs) {
    for (const file of files(dir)) {
      if (dir === packageStore && file.split(path.sep)[0] === sourcePackage) continue;
      const size = statSync(path.join(dir, file)).size;
      entries++;
      bytes += size;
      if (file === "cache-inputs.json" || file.split(path.sep).includes("module-inputs")) indexBytes += size;
    }
  }
  return { entries, bytes, indexBytes };
}

const sumByLabel = (rows, key) => {
  const result = {};
  for (const row of rows) result[row.label] = (result[row.label] ?? 0) + row[key];
  return result;
};

export function buildCounters(event) {
  const stageCount = (label) => event.stages.filter((stage) => stage.label === label).length;
  const decisions = event["module-cache"];
  const specializations = event.specializations;
  const sum = (field) => specializations?.reduce((total, entry) => total + entry[field], 0) ?? null;
  return {
    backendEmits: stageCount("Emitting backend output"),
    buildCacheHits: stageCount("Restoring cached artifacts"),
    modulesChecked: event.modules?.length ?? null,
    modulesReused: decisions?.filter((d) => d.reason === "reused").length ?? null,
    modulesRestored: decisions?.filter((d) => d.reason === "taken from the store").length ?? null,
    specializationsBuilt: sum("built"),
    specializationsReused: sum("reused"),
  };
}

function buildCommand(binary, target) {
  const args = ["build", "--profile", "release", "--target", target, "--out-dir", "dist",
    "--timings", "--diagnostics", "json", "--color", "never", "--offline"];
  if (target === "js") args.push("--runtime", "rt");
  const platform = process.platform;
  const osTime = existsSync("/usr/bin/time") && ["darwin", "linux"].includes(platform);
  const flags = platform === "darwin" ? ["-lp"] : ["-f", "flick-max-rss-kib=%M"];
  return { file: osTime ? "/usr/bin/time" : binary, args: osTime ? [...flags, binary, ...args] : args, osTime };
}

function buildOptions(project, env) {
  return { cwd: project, env, encoding: "utf8", maxBuffer: 64 * 1024 * 1024, timeout: 300_000 };
}

// Resolve when the compiler exits. Call measureBuild only after the measured
// interval to keep running the output and hashing its artifacts outside it.
export function startBuild({ binary, target, project, env }) {
  const { file, args, osTime } = buildCommand(binary, target);
  const started = performance.now();
  return new Promise((resolve, reject) => {
    execFile(file, args, buildOptions(project, env), (error, _stdout, stderr) => {
      if (error && !Number.isInteger(error.code)) return reject(error);
      resolve({ status: error?.code ?? 0, stderr, osTime, wallMs: performance.now() - started });
    });
  });
}

function buildProcess(binary, target, project, env) {
  const { file, args, osTime } = buildCommand(binary, target);
  const started = performance.now();
  const result = spawnSync(file, args, buildOptions(project, env));
  return { ...result, osTime, wallMs: performance.now() - started };
}

function decodeBuild(result) {
  const { osTime, wallMs } = result;
  const platform = process.platform;
  if (result.error) throw result.error;
  assert.ok(result.status === 0 || result.status === 1, result.stderr);
  const events = result.stderr.split("\n").filter((line) => line.startsWith("{")).map((line) => JSON.parse(line));
  const timings = events.findLast((event) => event.type === "timings");
  assert.ok(timings, result.stderr);
  const peak = platform === "darwin" ? /^\s*(\d+)\s+maximum resident set size/m.exec(result.stderr)
    : /^flick-max-rss-kib=(\d+)$/m.exec(result.stderr);
  if (osTime) assert.ok(peak, "OS timing command did not report peak RSS");
  return { status: result.status, wallMs, peakRssBytes: peak ? Number(peak[1]) * (platform === "linux" ? 1024 : 1) : null,
    timings, diagnostics: events.filter((event) => event.type === "diagnostic") };
}

export function measureBuild({ binary, target, project, env, expected, errorCode }, completed) {
  const result = decodeBuild(completed ?? buildProcess(binary, target, project, env));
  const { timings, diagnostics } = result;
  const errors = diagnostics.filter((d) => d.severity === "error");
  let stdout = null, artifactSha256 = null;
  if (errorCode) {
    assert.equal(result.status, 1, "expected the edited project to be rejected");
    assert.deepEqual(errors.map((e) => e.code), [errorCode], JSON.stringify(diagnostics));
  } else {
    assert.equal(result.status, 0, JSON.stringify(diagnostics));
    assert.deepEqual(errors, []);
    const directory = path.join(project, "dist");
    const goName = process.platform === "win32" ? "flick-main.exe" : "flick-main";
    const commands = {
      js: [[process.execPath, path.join(directory, "flick-main.js")]],
      go: [[path.join(directory, goName)]],
      vm: ["0", "1"].map((tier) => [binary, "run", "--target", "vm", "--vm-tier", tier, path.join(directory, "main.fvm")]),
    };
    for (const [command, ...args] of commands[target]) {
      const run = spawnSync(command, args, { cwd: project, env, encoding: "utf8", timeout: 60_000 });
      if (run.error) throw run.error;
      assert.equal(run.status, 0, run.stderr);
      assert.equal(run.stdout, expected + "\n");
    }
    stdout = expected;
    artifactSha256 = artifactHash(directory);
  }
  return {
    wallMs: result.wallMs, peakRssBytes: result.peakRssBytes, counts: buildCounters(timings),
    stagesUs: sumByLabel(timings.stages, "micros"), phasesUs: sumByLabel(timings.phases, "micros"),
    metricBytes: sumByLabel(timings.metrics ?? [], "bytes"), moduleDecisions: timings["module-cache"],
    specializations: timings.specializations ?? null,
    cacheMisses: timings["cache-misses"], observation: { stdout, diagnostics, artifactSha256 },
  };
}
