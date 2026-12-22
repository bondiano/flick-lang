// Verify severe-degradation thresholds, suite aggregation, skipped-suite
// handling, and Markdown report generation in tools/perf/triage.mjs.
//   node --test tools/perf/triage.test.mjs
import assert from "node:assert/strict";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { METRICS, SUITES } from "./metrics.mjs";
import {
  classifyMetric,
  loadSuitesFromDir,
  regressionFingerprint,
  renderRegressionIssue,
  renderStepSummary,
  renderWeeklyDigest,
  renderWeeklySnapshotComment,
  severeLimitFor,
  triageSuites,
} from "./triage.mjs";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../..");
const realBudgets = JSON.parse(readFileSync(path.join(root, "tools/perf/budgets.json"), "utf8"));

test("SUITES partitions METRICS completely with zero duplicates", () => {
  const seen = new Set();
  for (const [suite, list] of Object.entries(SUITES)) {
    assert.ok(list.length > 0, `empty suite ${suite}`);
    for (const metric of list) {
      assert.ok(Object.hasOwn(METRICS, metric), `unknown metric ${metric} in suite ${suite}`);
      assert.ok(!seen.has(metric), `duplicate metric ${metric} across suites`);
      seen.add(metric);
    }
  }
  assert.deepEqual([...seen].sort(), Object.keys(METRICS).sort());
});

test("severe thresholds distinguish mild jitter from severe degradation across metric kinds", () => {
  // Lower-is-better timed metric: budget 3400, tol 25% -> limit 4250, severe 5312.5
  const checkBudget = { budget: 3400, tolerance: 0.25 };
  assert.equal(severeLimitFor("check.corpus", checkBudget), 5312.5);
  assert.equal(classifyMetric("check.corpus", 4000, checkBudget).severity, "ok");
  assert.equal(classifyMetric("check.corpus", 4500, checkBudget).severity, "warning");
  assert.equal(classifyMetric("check.corpus", 5400, checkBudget).severity, "severe");

  // Higher-is-better throughput: budget 8500, tol 25% -> limit 6375, severe 4781.25
  const rpsBudget = { budget: 8500, tolerance: 0.25 };
  assert.equal(severeLimitFor("load.json.go.rps", rpsBudget), 4781.25);
  assert.equal(classifyMetric("load.json.go.rps", 7000, rpsBudget).severity, "ok");
  assert.equal(classifyMetric("load.json.go.rps", 5500, rpsBudget).severity, "warning");
  assert.equal(classifyMetric("load.json.go.rps", 4500, rpsBudget).severity, "severe");

  // Binary size: budget 10_000_000, tol 5% -> limit 10_500_000, severe 11_550_000 (+10% past limit)
  const binBudget = { budget: 10_000_000, tolerance: 0.05 };
  assert.equal(Math.round(severeLimitFor("load.json.go.binary", binBudget)), 11_550_000);
  assert.equal(classifyMetric("load.json.go.binary", 10_800_000, binBudget).severity, "warning");
  assert.equal(classifyMetric("load.json.go.binary", 11_600_000, binBudget).severity, "severe");

  // Zero-tolerance deterministic VM counters: >= 5% is severe, small wobble is warning
  const dispBudget = { budget: 1000, tolerance: 0 };
  assert.equal(severeLimitFor("vm.bench.numeric.dispatches", dispBudget), 1050);
  assert.equal(classifyMetric("vm.bench.numeric.dispatches", 1010, dispBudget).severity, "warning");
  assert.equal(classifyMetric("vm.bench.numeric.dispatches", 1055, dispBudget).severity, "severe");

  // Higher-is-better zero-tolerance native_calls: any drop below budget is severe
  const nativeBudget = { budget: 2, tolerance: 0 };
  assert.equal(classifyMetric("vm.bench.numeric.native_calls", 2, nativeBudget).severity, "ok");
  assert.equal(classifyMetric("vm.bench.numeric.native_calls", 1, nativeBudget).severity, "severe");

  // Scaling ratio (tolerance 0, unit x): any breach is severe
  const scaleBudget = { budget: 1.5, tolerance: 0 };
  assert.equal(classifyMetric("build.scaling.ratio", 1.6, scaleBudget).severity, "severe");

  // Report-only (budget: null) never fails
  assert.equal(classifyMetric("fmt.corpus", 99999, { budget: null, tolerance: 0.25 }).severity, "info");
});

test("sharp jump vs previous run combined with budget breach escalates to severe", () => {
  const vmDisp = { budget: 110, tolerance: 0.5 }; // limit 165, severe 206.25
  // 180 ms is mild on its own (between 165 and 206.25)...
  assert.equal(classifyMetric("vm.dispatch", 180, vmDisp, { previousValue: 160 }).severity, "warning");
  // ...but jumping from 100 ms to 180 ms (+80% regression) AND breaching budget escalates to severe.
  assert.equal(classifyMetric("vm.dispatch", 180, vmDisp, { previousValue: 100 }).severity, "severe");
});

test("runner CPU overrides apply before severe classification", () => {
  const ssrBudget = realBudgets["load.ssr.rps"];
  // AMD EPYC 7763 has budget 3300 ±25% -> limit 2475, severe 1856.25
  assert.equal(
    classifyMetric("load.ssr.rps", 2600, ssrBudget, { cpu: "AMD EPYC 7763 64-Core" }).severity,
    "ok",
  );
  assert.equal(
    classifyMetric("load.ssr.rps", 2000, ssrBudget, { cpu: "AMD EPYC 7763 64-Core" }).severity,
    "warning",
  );
  assert.equal(
    classifyMetric("load.ssr.rps", 1800, ssrBudget, { cpu: "AMD EPYC 7763 64-Core" }).severity,
    "severe",
  );
});

test("fast nightly triage skips weekly suites without marking them missing or failed", () => {
  const compilerRows = SUITES.compiler.map((metric) => ({
    metric,
    value: realBudgets[metric].budget ?? 100,
    unit: METRICS[metric].unit,
  }));
  const vmRows = SUITES.vm.map((metric) => ({
    metric,
    value: metric === "vm.dispatch" ? 250 : (realBudgets[metric].budget ?? 10),
    unit: METRICS[metric].unit,
  }));

  const triage = triageSuites({
    suites: {
      compiler: { status: "success", rows: compilerRows, errors: [], environment: { cpu: "Test CPU" } },
      vm: { status: "failure", rows: vmRows, errors: ["vm.dispatch is 250 ms..."], environment: { cpu: "Test CPU" } },
      "scaling-and-size": { status: "success", errors: [], summaryMarkdown: "bundle ok" },
      load: { status: "skipped" },
      "flick-bench": { status: "skipped" },
      bench: { status: "skipped" },
    },
    budgets: realBudgets,
    meta: { tier: "fast", sha: "abcdef1234567890", ref: "main", runUrl: "https://example/run/1", runId: "1", date: "2026-12-20" },
  });

  assert.equal(triage.areas.load.status, "skipped");
  assert.equal(triage.areas["flick-bench"].status, "skipped");
  assert.equal(triage.areas.bench.status, "skipped");
  assert.deepEqual(triage.severeAreas, ["vm"]);
  assert.equal(triage.counts.severe, 1);
  assert.equal(triage.counts.measured, SUITES.compiler.length + SUITES.vm.length);

  const summary = renderStepSummary(triage);
  assert.match(summary, /## Performance Report \(fast\)/);
  assert.match(summary, /\| `load` \| ⏭️ skipped \|/);
  assert.match(summary, /\| `vm\.dispatch` \| 250 \| ms \|.*🔴 severe/);

  const weekly = renderWeeklyDigest(triage);
  assert.match(weekly, /<!-- flick-perf-report:weekly -->/);
  assert.match(weekly, /# Weekly Performance Digest \(2026-12-20\)/);

  const snap = renderWeeklySnapshotComment(triage);
  assert.match(snap, /<!-- flick-perf-weekly-run:1 -->/);
  assert.match(snap, /`vm\.dispatch`/);

  const issue = renderRegressionIssue("vm", triage.areas.vm, triage.meta);
  assert.equal(issue.title, "Perf regression (vm): vm.dispatch");
  assert.match(issue.body, /<!-- flick-perf-regression:vm -->/);
  assert.match(issue.body, /just perf-suite vm/);
  assert.equal(issue.fingerprint, regressionFingerprint(triage.areas.vm));
});

test("a suite whose result file is missing is one failure, not a regression of each metric", () => {
  const dir = mkdtempSync(path.join(tmpdir(), "perf-triage-"));
  try {
    writeFileSync(path.join(dir, "perf-compiler.json"), JSON.stringify([{ metric: "check.corpus", value: 3000 }]));
    const suites = loadSuitesFromDir(dir, { compiler: "success", vm: "success" });
    const triage = triageSuites({ suites, budgets: realBudgets });
    assert.deepEqual(triage.areas.vm.severe, []);
    assert.deepEqual(triage.areas.vm.suiteErrors, ["no metric results of `vm` were found"]);
    assert.ok(triage.areas.vm.hasSevere);
    // a metric absent from a file that exists is still severe
    assert.ok(triage.areas.compiler.severe.some((m) => m.metric === "fmt.corpus"));
  } finally {
    rmSync(dir, { recursive: true });
  }
});

test("each suite uploads every file from target/, so its artifact keeps no directory prefix", () => {
  const workflow = readFileSync(path.join(root, ".github/workflows/perf.yml"), "utf8");
  const uploads = [...workflow.matchAll(/name: perf-suite-[\w-]+\n\s+path: \|\n((?: {12}\S+\n)+)/g)];
  assert.equal(uploads.length, 6);
  for (const [, paths] of uploads) {
    for (const file of paths.trim().split(/\s+/)) assert.match(file, /^target\/[^/]+$/);
  }
});

test("suite crash without metric rows still surfaces as a severe area failure", () => {
  const triage = triageSuites({
    suites: {
      compiler: { status: "failure", rows: [], errors: ["build of examples/mtl exited with 1"] },
    },
    budgets: realBudgets,
    meta: { tier: "fast", sha: "1234567890ab", date: "2026-12-20" },
  });
  assert.deepEqual(triage.severeAreas, ["compiler"]);
  assert.ok(triage.areas.compiler.suiteErrors.includes("build of examples/mtl exited with 1"));
});
