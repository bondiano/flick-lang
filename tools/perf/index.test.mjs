import assert from "node:assert/strict";
import { test } from "node:test";
import {
  METRICS,
  SUITES,
  assertChecksum,
  benchCounterValues,
  budgetOn,
  coldStart,
  expectedEnsuringChecksum,
  expectedMtlChecksum,
  expectedNumericChecksum,
  expectedQueueChecksum,
  expectedRowsChecksum,
  expectedStreamChecksum,
  expectedValidationChecksum,
  formatVmComparisonTable,
  nsPerOperation,
  parsePerfArgs,
  parseVmStats,
  peakRss,
  phaseMillis,
  report,
  stageMillis,
  timingsEvent,
} from "./index.mjs";
import { createServer } from "node:http";
import { copyFileSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";

const budgets = Object.fromEntries(Object.keys(METRICS).map((key) => [key, { budget: null, tolerance: 0.25 }]));

test("a stopped run retains measurements, budget failures and its cause", () => {
  const result = report({ "check.corpus": 26271 }, { ...budgets, "check.corpus": { budget: 3400, tolerance: 0.25 } }, ["SSR build failed"]);
  assert.deepEqual(result.rows, [{ metric: "check.corpus", value: 26271, unit: "ms" }]);
  assert.ok(result.errors.includes("SSR build failed"));
  assert.ok(result.errors.some((e) => e.includes("check.corpus is 26271")));
  assert.ok(result.errors.some((e) => e.includes("load.ssr.rps was not measured")));
  assert.match(result.table, /load.ssr.rps \| — .*not measured/);
});

test("every metric must be finite and have a budget entry", () => {
  const values = Object.fromEntries(Object.keys(METRICS).map((key) => [key, 1]));
  assert.deepEqual(report(values, budgets).errors, []);
  assert.ok(report({ ...values, "check.corpus": NaN }, budgets).errors.some((e) => e.includes("check.corpus was not measured")));
  assert.ok(report(values, {}).errors.some((e) => e.includes("has no entry")));
});

test("a build's emission stage is read from its timings event", () => {
  const stderr = [
    "warning: something",
    '{"type":"diagnostic"}',
    '{"type":"timings","stages":[{"label":"Resolving project","micros":7000},{"label":"Emitting backend output","micros":365400}]}',
    "{not json",
  ].join("\n");
  const event = timingsEvent(stderr);
  assert.equal(stageMillis(event, "Emitting backend output"), 365.4);
  assert.ok(Number.isNaN(stageMillis(event, "Saving build cache")));
  assert.equal(timingsEvent("no events"), undefined);
  assert.ok(Number.isNaN(stageMillis(undefined, "Emitting backend output")));
});

test("the scaling probe loads while the performance driver is awaiting it", (t) => {
  const dir = mkdtempSync(path.join(tmpdir(), "flick-perf-import-"));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  for (const file of ["build-scaling.mjs", "wide-graph.mjs"]) {
    copyFileSync(new URL(file, import.meta.url), path.join(dir, file));
  }
  // The actual driver is busy running benchmarks at its top-level await.
  const entry = path.join(dir, "index.mjs");
  writeFileSync(entry, 'export let phaseMillis, stageMillis, timingsEvent;\nawait import("./build-scaling.mjs");\n');
  const run = spawnSync(process.execPath, [entry], { encoding: "utf8", timeout: 5000 });
  assert.ifError(run.error);
  assert.equal(run.status, 0, run.stderr);
});

test("the scaling ratio tells linear request preparation from quadratic", async () => {
  const { perModuleRatio } = await import("./build-scaling.mjs");
  const rows = (cost) =>
    [100, 1000].map((width) => ({ width, perModule: (150 + cost(width + 1)) / (width + 1) }));
  assert.ok(perModuleRatio(rows((n) => 0.4 * n)) < 1);
  assert.ok(perModuleRatio(rows((n) => 0.01 * n * n)) > 1.5);
});

test("a phase that runs more than once is summed", () => {
  const event = { phases: [{ label: "backend packages report", micros: 1500 }, { label: "other", micros: 9 }, { label: "backend packages report", micros: 500 }] };
  assert.equal(phaseMillis(event, "backend packages report"), 2);
  assert.ok(Number.isNaN(phaseMillis(event, "missing")));
});

test("unavailable RSS stays missing without discarding the other measurements", () => {
  assert.ok(Number.isNaN(peakRss("hover, 50 samples p95 0.3 ms")));
});

test("cold start measures fresh HTTP servers and waits for each to exit", async () => {
  const reservation = createServer();
  await new Promise((resolve) => reservation.listen(0, "127.0.0.1", resolve));
  const port = reservation.address().port;
  await new Promise((resolve) => reservation.close(resolve));
  const program = 'require("node:http").createServer((req,res)=>res.end("ready")).listen(Number(process.env.PORT),"127.0.0.1")';
  const ms = await coldStart([process.execPath, "-e", program], { port, path: "/{id}" }, 2);
  assert.ok(Number.isFinite(ms) && ms > 0);
  await assert.rejects(fetch(`http://127.0.0.1:${port}/after`));
});

test("cold start rejects an HTTP listener owned by another process", async () => {
  const server = createServer((_req, res) => res.end("unrelated"));
  await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));
  try {
    const port = server.address().port;
    await assert.rejects(coldStart([process.execPath, "-e", "process.exit(1)"], { port, path: "/" }, 1), /in use|occupied/);
  } finally {
    await new Promise((resolve) => server.close(resolve));
  }
});

test("a runner's CPU model selects its own budget, any other CPU the metric's", () => {
  const ssr = { budget: 5200, tolerance: 0.25, runners: { "AMD EPYC 7763": { budget: 3300, reason: "slower CPU" } } };
  const on = (cpu) => report({ "load.ssr.rps": 3300 }, { ...budgets, "load.ssr.rps": ssr }, [], cpu);
  const slow = on("AMD EPYC 7763 64-Core Processor");
  assert.ok(!slow.errors.some((e) => e.includes("load.ssr.rps is")), slow.errors.join("\n"));
  assert.match(slow.table, /load.ssr.rps \| 3300 \| req\/s \| 3300 on AMD EPYC 7763 \|/);
  const fast = on("Intel(R) Xeon(R) 6975P-C");
  assert.ok(fast.errors.includes("load.ssr.rps is 3300 req/s, past its budget of 5200 req/s with a tolerance of 25%"));
  assert.equal(budgetOn(ssr).budget, 5200);
  const failed = report({ "load.ssr.rps": 2000 }, { ...budgets, "load.ssr.rps": ssr }, [], "AMD EPYC 7763 64-Core Processor");
  assert.ok(failed.errors.some((e) => e.endsWith("on AMD EPYC 7763")), failed.errors.join("\n"));
});

test("a runner's entry without a budget is an error, not a pass", () => {
  const ssr = { budget: 5200, tolerance: 0.25, runners: { "AMD EPYC 7763": { reason: "slower CPU" } } };
  const result = report({ "load.ssr.rps": 1 }, { ...budgets, "load.ssr.rps": ssr }, [], "AMD EPYC 7763 64-Core Processor");
  assert.ok(result.errors.includes("load.ssr.rps on AMD EPYC 7763 has no budget in tools/perf/budgets.json"), result.errors.join("\n"));
});

test("VM benchmark checksums reject any stdout mismatch", () => {
  assert.equal(expectedNumericChecksum(), "2999998");
  assert.equal(expectedValidationChecksum(), "12824623 59485230");
  assert.equal(expectedMtlChecksum(), "574135");
  assert.equal(expectedRowsChecksum(), "49484470");
  assert.equal(expectedStreamChecksum(), "554297");
  assert.equal(expectedQueueChecksum(), "796956");
  assert.equal(expectedEnsuringChecksum(), "337875 200000");
  assert.doesNotThrow(() => assertChecksum("numeric", "vm", "2999998\n", "2999998"));
  assert.throws(
    () => assertChecksum("numeric", "vm", "2999997\n", "2999998"),
    /numeric \(vm\) checksum mismatch: expected "2999998", got "2999997"/,
  );
  assert.throws(
    () => assertChecksum("validation", "go", "12824623 0\n", "12824623 59485230"),
    /validation \(go\) checksum mismatch/,
  );
});

test("the comparison counts the operations of a workload without its start-up", () => {
  const stats = { instructions_dispatched: 9_000, allocations: 480, frames: 580, native_calls: 0, region_calls: 16 };
  const row = { name: "queue", vmMs: 160, jsMs: 1200, goMs: 30, tsEffectMs: 300, stats };
  const perOperation = { operations: 200, vm: nsPerOperation(160, 10, 200_000), js: 6000, go: 125, tsEffect: 1000 };
  assert.doesNotMatch(formatVmComparisonTable([row]), /one operation/);
  assert.match(
    formatVmComparisonTable([{ ...row, perOperation }]),
    /\| queue \| 750 \| 6000 \| 125 \| 1000 \| 6\.0 \| 45\.0 \| 2\.4 \| 2\.9 \|/,
  );
});

test("parseVmStats validates deterministic counters and rejects leaks or missing fields", () => {
  const valid = JSON.stringify({
    tier: "engine",
    native: true,
    instructions_dispatched: 42,
    allocations: 10,
    peak_live_objects: 5,
    frees: 10,
    dups: 2,
    drops: 12,
    reuses: 0,
    frames: 4,
    native_calls: 1,
    region_calls: 3,
    loop_bailouts: 0,
    region_bailouts: 0,
    guard_fallbacks: 0,
  });
  const parsed = parseVmStats("numeric", `${valid}\n`);
  assert.deepEqual(benchCounterValues("numeric", parsed), {
    "vm.bench.numeric.dispatches": 42,
    "vm.bench.numeric.allocations": 10,
    "vm.bench.numeric.peak_objects": 5,
    "vm.bench.numeric.frames": 4,
    "vm.bench.numeric.native_calls": 4,
  });

  const leaked = JSON.stringify({ ...parsed, frees: 9 });
  assert.throws(() => parseVmStats("numeric", leaked), /VM heap leak detected/);
  assert.throws(() => parseVmStats("numeric", '{"tier":"engine"}'), /missing non-negative VM stat/);
  assert.throws(() => parseVmStats("numeric", JSON.stringify({ ...parsed, tier: "native" })), /must report `tier`/);
  assert.throws(() => parseVmStats("numeric", JSON.stringify({ ...parsed, native: undefined })), /boolean `native`/);
  assert.throws(() => parseVmStats("numeric", "not-json"), /invalid --stats-json output/);
});

test("VM counter budgets enforce zero-tolerance exact regressions in both directions", () => {
  const allValues = Object.fromEntries(Object.keys(METRICS).map((key) => [key, 10]));
  const vmBudgets = {
    ...budgets,
    "vm.bench.numeric.dispatches": { budget: 10, tolerance: 0 },
    "vm.bench.numeric.allocations": { budget: 10, tolerance: 0 },
    "vm.bench.numeric.peak_objects": { budget: 10, tolerance: 0 },
    "vm.bench.numeric.frames": { budget: 10, tolerance: 0 },
    "vm.bench.numeric.native_calls": { budget: 10, tolerance: 0 },
  };
  assert.deepEqual(report(allValues, vmBudgets).errors, []);

  // Any single extra dispatch/allocation/frame fails immediately at tolerance 0.
  for (const key of [
    "vm.bench.numeric.dispatches",
    "vm.bench.numeric.allocations",
    "vm.bench.numeric.peak_objects",
    "vm.bench.numeric.frames",
  ]) {
    const res = report({ ...allValues, [key]: 11 }, vmBudgets);
    assert.ok(res.errors.some((e) => e.includes(`${key} is 11 count`)), res.errors.join("\n"));
  }

  // Dropping native_calls below budget fails because higher is better.
  const nativeDrop = report({ ...allValues, "vm.bench.numeric.native_calls": 9 }, vmBudgets);
  assert.ok(
    nativeDrop.errors.some((e) => e.includes("vm.bench.numeric.native_calls is 9 count")),
    nativeDrop.errors.join("\n"),
  );
  // Higher native_calls or lower dispatches passes and notes slack.
  const improved = report(
    { ...allValues, "vm.bench.numeric.dispatches": 9, "vm.bench.numeric.native_calls": 11 },
    vmBudgets,
  );
  assert.deepEqual(improved.errors, []);
  assert.ok(improved.notes.some((n) => n.includes("vm.bench.numeric.dispatches")));
  assert.ok(improved.notes.some((n) => n.includes("vm.bench.numeric.native_calls")));
});

test("suite selection parses cleanly and scopes report() to that suite's metrics only", () => {
  assert.equal(parsePerfArgs(["target/release/flick"]).suite, "all");
  assert.equal(parsePerfArgs(["target/release/flick", "--suite", "vm"]).suite, "vm");
  assert.throws(() => parsePerfArgs(["target/release/flick", "--suite", "nope"]), /unknown suite/);

  const vmValues = Object.fromEntries(SUITES.vm.map((m) => [m, 10]));
  const vmResult = report(vmValues, budgets, [], "", SUITES.vm);
  assert.deepEqual(vmResult.errors, []);
  assert.equal(vmResult.rows.length, SUITES.vm.length);
});
