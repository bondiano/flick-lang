// An initialized real compiler.worker.ts in Chromium, without building the site.
// node tools/playground-bench/index.mjs <wasm-bindgen web directory> [report.json]
// SAMPLES=20 WARMUP=3 CHROMIUM=/path/to/chromium; WORKER_SOURCE pins an older worker.
// PACKAGES=std (default), PACKAGES= or PACKAGES=none (Prelude-only), or e.g. PACKAGES=std,ui,http.
// FIXTURES=hello,classes,sales-report (or "prelude" for a Prelude-only program).
// ENGINE=node runs the same worker and backend component worker in Node/V8 when Chromium is unavailable.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { readFileSync, writeFileSync } from "node:fs";
import { cpus, platform, arch } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { gzipSync } from "node:zlib";
import { createHarness, PRELUDE_FIXTURE } from "./harness.mjs";

const root = fileURLToPath(new URL("../..", import.meta.url));
const playgroundDir = path.join(root, "docs/src/playground");
const wasmDirectory = path.resolve(process.argv[2] ?? "docs/src/playground/wasm");
const output = process.argv[3];
const samples = Number(process.env.SAMPLES ?? 20);
const warmup = Number(process.env.WARMUP ?? 3);
assert.ok(Number.isInteger(samples) && samples > 0, "SAMPLES must be positive");
assert.ok(Number.isInteger(warmup) && warmup >= 0, "WARMUP must be nonnegative");
const engine = process.env.ENGINE ?? "chromium";
assert.ok(["chromium", "node"].includes(engine), "ENGINE must be chromium or node");
const selectedPackages = process.env.PACKAGES === undefined
  ? ["std"]
  : (process.env.PACKAGES.trim() === "" || process.env.PACKAGES.trim() === "none"
    ? []
    : process.env.PACKAGES.split(",").map((s) => s.trim()).filter(Boolean));

const workerPath = process.env.WORKER_SOURCE ?? path.join(playgroundDir, "compiler.worker.ts");
const workerSource = readFileSync(workerPath, "utf8");
const hash = (bytes) => createHash("sha256").update(bytes).digest("hex");

const fixtureNames = (process.env.FIXTURES ?? "hello,classes,sales-report").split(",");
const fixtures = fixtureNames.map((name) => {
  assert.match(name, /^[a-z-]+$/);
  const source = name === "prelude"
    ? PRELUDE_FIXTURE
    : readFileSync(path.join(playgroundDir, `examples/${name}.fl`), "utf8");
  return { name, source, sha256: hash(source) };
});

const { wasmBytes, openSession } = createHarness({
  root,
  playgroundDir,
  wasmDirectory,
  workerSource,
  engine,
});

const session = await openSession();
try {
  const { cold, runs, validation } = await session.evaluate(async ({ fixtures, packages, samples, warmup }) => {
    const open = async () => {
      const openedAt = performance.now();
      const worker = new Worker("/probe.worker.js", { type: "module" });
      await new Promise((resolve, reject) => {
        const timeout = setTimeout(() => reject(new Error("worker initialization timed out")), 120_000);
        worker.onmessage = (event) => { if (event.data.ready) { clearTimeout(timeout); resolve(); } };
        worker.onerror = (event) => { clearTimeout(timeout); reject(new Error(event.message)); };
      });
      const workerReadyMs = performance.now() - openedAt;
      // The page connects the backend worker, as playground/compiler.ts does.
      let backend;
      const connectBackend = (backendPortReady) => {
        backend = new Worker("/backend.worker.ts", { type: "module" });
        backend.onerror = (event) => worker.postMessage({ backendPortError: event.message });
        const { port1, port2 } = new MessageChannel();
        backend.postMessage({ action: "attach_port", id: 0 }, [port2]);
        worker.postMessage({ backendPortReady }, [port1]);
      };
      const close = () => Promise.all([worker.terminate(), backend?.terminate()]);
      let id = 0;
      const request = (operation) => new Promise((resolve, reject) => {
        const at = performance.now();
        const expected = ++id;
        const timeout = setTimeout(() => reject(new Error(`${operation.action} timed out`)), 120_000);
        worker.onmessage = (event) => {
          if ("backendPortRequest" in event.data) return connectBackend(event.data.backendPortRequest);
          clearTimeout(timeout);
          if (event.data.error) reject(new Error(event.data.error));
          else if (event.data.id !== expected) reject(new Error("stale worker reply"));
          else resolve({ ...event.data, roundTripMs: performance.now() - at });
        };
        worker.onerror = (event) => { clearTimeout(timeout); reject(new Error(event.message)); };
        worker.postMessage({ ...operation, id: expected });
      });
      return { close, request, workerReadyMs };
    };
    // Measure cold worker startup + load + first check + first debug build per fixture.
    const cold = [];
    for (const fixture of fixtures) {
      const { close, request, workerReadyMs } = await open();
      const loaded = await request({ action: "load" });
      const firstCheck = await request({ action: "check", source: fixture.source, packages });
      if (firstCheck.result.some((d) => d.severity === "error")) {
        throw new Error(`cold check failed for ${fixture.name} with packages=[${packages.join(",")}]: ${JSON.stringify(firstCheck.result)}`);
      }
      const firstBuild = await request({ action: "build", source: fixture.source, profile: "debug", packages });
      if (!firstBuild.result.files || !firstBuild.result.entry) {
        throw new Error(`cold build failed for ${fixture.name}: ${JSON.stringify(firstBuild.result)}`);
      }
      await close();
      cold.push({
        fixture: fixture.name,
        packages,
        workerReadyMs,
        loadMs: loaded.roundTripMs,
        loadWorkerMs: loaded.measurement.workerMs,
        firstCheckMs: firstCheck.roundTripMs,
        firstCheckWorkerMs: firstCheck.measurement.workerMs,
        firstBuildMs: firstBuild.roundTripMs,
        firstBuildWorkerMs: firstBuild.measurement.workerMs,
        peakLinearMemoryBytes: Math.max(
          loaded.measurement.linearMemoryBytes,
          firstCheck.measurement.linearMemoryBytes,
          firstBuild.measurement.linearMemoryBytes,
        ),
      });
    }
    const results = [];
    for (const fixture of fixtures) {
      for (const scenario of ["diagnostics-only", "edit-first-emit", "checked-first-emit", "unchanged-profile", "check-after-direct-run", "large-check-small-run"]) {
        const { close, request } = await open();
        const loaded = await request({ action: "load" });
        const observations = [];
        let peak = loaded.measurement.linearMemoryBytes;
        for (let i = -warmup; i < samples; ++i) {
          const source = fixture.source + "\n// edit " + i + "\n";
          if (scenario === "checked-first-emit") {
            const checked = await request({ action: "check", source, packages });
            if (checked.result.some((d) => d.severity === "error")) throw new Error(JSON.stringify(checked.result));
            peak = Math.max(peak, checked.measurement.linearMemoryBytes);
          } else if (scenario === "large-check-small-run") {
            const larger = source + Array.from({ length: 128 }, (_, n) => `\nvalue${n} : Int\nlet value${n} = ${n}\n`).join("");
            const checked = await request({ action: "check", source: larger, packages });
            if (checked.result.some((d) => d.severity === "error")) throw new Error(JSON.stringify(checked.result));
            peak = Math.max(peak, checked.measurement.linearMemoryBytes);
          } else if (scenario === "unchanged-profile" || scenario === "check-after-direct-run") {
            const built = await request({ action: "build", source, profile: "debug", packages });
            if (!built.result.files || !built.result.entry) throw new Error(JSON.stringify(built.result));
            peak = Math.max(peak, built.measurement.linearMemoryBytes);
          }
          const checking = scenario === "diagnostics-only" || scenario === "check-after-direct-run";
          const operation = checking
            ? { action: "check", source: scenario === "check-after-direct-run" ? source + "// next check\n" : source, packages }
            : { action: "build", source, profile: scenario === "unchanged-profile" ? "release" : "debug", packages };
          const measured = await request(operation);
          if (checking) {
            if (measured.result.some((d) => d.severity === "error")) throw new Error(JSON.stringify(measured.result));
          } else if (!measured.result.files || !measured.result.entry) {
            throw new Error(JSON.stringify(measured.result));
          }
          peak = Math.max(peak, measured.measurement.linearMemoryBytes);
          if (i >= 0) observations.push({ roundTripMs: measured.roundTripMs, ...measured.measurement });
        }
        await close();
        results.push({ fixture: fixture.name, packages, scenario, compilerVersion: loaded.result,
          initialLinearMemoryBytes: loaded.measurement.linearMemoryBytes, peakLinearMemoryBytes: peak, observations });
      }
    }
    // Exercise the production worker's revision semantics separately from
    // timing. Hash the complete payload, including JS, declarations, file
    // map, entry and diagnostics, for exact baseline/candidate comparison.
    const validation = [];
    const { close, request } = await open();
    const original = 'module Main exposing (answer, main)\n\nimport Host\nimport Platform\n// привет 😀\nanswer : String\nlet answer = "first"\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line answer\n';
    const revisions = [original, original.replace('"first"', '"second 🎉"'), original.replace('"first"', '42'), original.replace('"first"', '"fixed"'), "", original];
    for (let revision = 0; revision < revisions.length; ++revision) {
      const source = revisions[revision];
      for (const profile of ["debug", "release"]) {
        const { result } = await request({ action: "compile", source, profile, declarations: true, packages: ["std"] });
        const checked = await request({ action: "check", source, packages: ["std"] });
        if (JSON.stringify(result.diagnostics) !== JSON.stringify(checked.result)) throw new Error("compile/check diagnostics disagree");
        if (revision === 2) {
          if (result.code !== "" || result.dts !== "" || result.built.files !== null || result.built.entry !== null) throw new Error("stale output after invalid edit");
          const error = result.diagnostics.find((d) => d.severity === "error");
          const start = source.indexOf("42");
          if (!error || error.start !== start || error.end !== start + 2) throw new Error("invalid UTF-16 diagnostic range");
        } else if (source && (!result.code || !result.built.entry)) throw new Error("fixed source did not compile");
        if (source) {
          const at = source.lastIndexOf("answer");
          const hover = await request({ action: "hover", source, at, packages: ["std"] });
          if (hover.result?.from !== at || hover.result?.to !== at + 6) throw new Error("stale hover range after compile");
        }
        const digest = await crypto.subtle.digest("SHA-256", new TextEncoder().encode(JSON.stringify(result)));
        validation.push({ revision, profile, sha256: Array.from(new Uint8Array(digest), (b) => b.toString(16).padStart(2, "0")).join("") });
      }
    }
    await close();
    return { cold, runs: results, validation };
  }, { fixtures, packages: selectedPackages, samples, warmup });
  const distribution = (values) => {
    assert.ok(values.every((v) => Number.isFinite(v) && v >= 0), "invalid measured duration");
    const sorted = [...values].sort((a, b) => a - b);
    const percentile = (p) => sorted[Math.min(sorted.length - 1, Math.ceil(sorted.length * p) - 1)];
    return { min: sorted[0], p50: percentile(0.5), p95: percentile(0.95), max: sorted.at(-1) };
  };
  const report = {
    schema: 1, measuredAt: new Date().toISOString(),
    revision: process.env.BUILD_REVISION ?? execFileSync("git", ["rev-parse", "HEAD"], { cwd: root, encoding: "utf8" }).trim(),
    harnessRevision: execFileSync("git", ["rev-parse", "HEAD"], { cwd: root, encoding: "utf8" }).trim(),
    workingTree: execFileSync("git", ["status", "--porcelain"], { cwd: root, encoding: "utf8" }).trim(),
    host: { platform: platform(), arch: arch(), cpu: cpus()[0]?.model, node: process.version, engine, chromium: session.browserVersion, nodeV8: process.versions.v8 },
    samples, warmup, packages: selectedPackages, workerSha256: hash(workerSource),
    wasm: { sha256: hash(wasmBytes), rawBytes: wasmBytes.length, gzipBytes: gzipSync(wasmBytes, { level: 6 }).length },
    fixtures: fixtures.map(({ name, sha256 }) => ({ name, sha256 })),
    cold,
    validation,
    runs: runs.map((run) => ({ ...run,
      roundTripMs: distribution(run.observations.map((o) => o.roundTripMs)),
      workerMs: distribution(run.observations.map((o) => o.workerMs)),
      stages: Object.fromEntries([...new Set(run.observations.flatMap((o) => o.calls.map((c) => c.name)))].map((name) => [
        name, distribution(run.observations.map((o) => o.calls.filter((c) => c.name === name).reduce((sum, c) => sum + c.ms, 0))),
      ])),
      instrumentedStages: Object.fromEntries([...new Set(run.observations.flatMap((o) => o.stages.map((s) => s.id)))].map((id) => [
        ["", "parse", "resolve-check", "lower", "backend", "output-map", "json-stringify"][id],
        { exclusiveMs: distribution(run.observations.map((o) => o.stages.filter((s) => s.id === id).reduce((sum, s) => sum + s.exclusiveMs, 0))),
          inclusiveMs: distribution(run.observations.map((o) => o.stages.filter((s) => s.id === id).reduce((sum, s) => sum + s.inclusiveMs, 0))) },
      ])),
    })),
  };
  const json = JSON.stringify(report, null, 2) + "\n";
  if (output) writeFileSync(output, json);
  else process.stdout.write(json);
  for (const c of report.cold) {
    console.error(`cold ${c.fixture} [${c.packages.join(",")}]: workerReady ${c.workerReadyMs.toFixed(1)} ms, load ${c.loadMs.toFixed(1)} ms, firstCheck ${c.firstCheckMs.toFixed(1)} ms, firstBuild ${c.firstBuildMs.toFixed(1)} ms`);
  }
  for (const run of report.runs) console.error(`${run.fixture} [${run.packages.join(",")}] ${run.scenario}: ${run.workerMs.p50.toFixed(2)} ms p50, ${run.workerMs.p95.toFixed(2)} ms p95; ${(run.peakLinearMemoryBytes / 1048576).toFixed(2)} MiB peak linear memory`);
} finally {
  await session.close();
}
