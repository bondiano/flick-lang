// Verify weekly digest and severe-degradation issue creation, deduplication,
// update, and recovery behavior without touching GitHub.
//   node --test .github/scripts/perf-issues.test.mjs
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { METRICS, SUITES } from "../../tools/perf/metrics.mjs";
import { renderWeeklyDigest, triageSuites } from "../../tools/perf/triage.mjs";
import { syncPerfIssues } from "./perf-issues.mjs";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../..");
const realBudgets = JSON.parse(readFileSync(path.join(root, "tools/perf/budgets.json"), "utf8"));

function fakeClient(initialIssues = []) {
  const issues = initialIssues.map((i) => ({ ...i, comments: [...(i.comments ?? [])] }));
  let nextNum = Math.max(0, ...issues.map((i) => i.number)) + 1;
  return {
    issues,
    listOpenPerfIssues() {
      return issues.filter((i) => i.state !== "closed");
    },
    listComments(num) {
      return issues.find((i) => i.number === num)?.comments ?? [];
    },
    createIssue({ title, body, labels }) {
      const created = { number: nextNum++, title, body, labels, state: "open", comments: [] };
      issues.push(created);
      return created;
    },
    updateIssue(num, { title, body }) {
      const issue = issues.find((i) => i.number === num);
      issue.title = title;
      issue.body = body;
      return issue;
    },
    createComment(num, body) {
      const issue = issues.find((i) => i.number === num);
      issue.comments.push({ body });
    },
  };
}

function makeSuiteRows(suite, overrides = {}) {
  return SUITES[suite].map((metric) => ({
    metric,
    value: Object.hasOwn(overrides, metric) ? overrides[metric] : (realBudgets[metric].budget ?? 100),
    unit: METRICS[metric].unit,
  }));
}

test("creates a weekly digest once, then updates body and appends one comment per run", () => {
  const client = fakeClient();
  const triage1 = triageSuites({
    suites: {
      compiler: { status: "success", rows: makeSuiteRows("compiler") },
      vm: { status: "success", rows: makeSuiteRows("vm") },
    },
    budgets: realBudgets,
    meta: { tier: "full", sha: "111111111111", runId: "100", date: "2026-12-21", runUrl: "https://example/100" },
  });

  const a1 = syncPerfIssues({
    triage: triage1,
    weeklyBody: renderWeeklyDigest(triage1),
    publishWeekly: true,
    client,
  });
  assert.deepEqual(a1.map((a) => a.type), ["create_weekly_digest"]);
  assert.equal(client.issues.length, 1);
  assert.deepEqual(client.issues[0].labels, ["area:performance"]);

  // Second Monday run updates the same rolling issue and appends one snapshot comment.
  const triage2 = triageSuites({
    suites: {
      compiler: { status: "success", rows: makeSuiteRows("compiler") },
      vm: { status: "success", rows: makeSuiteRows("vm") },
    },
    budgets: realBudgets,
    meta: { tier: "full", sha: "222222222222", runId: "200", date: "2026-12-28", runUrl: "https://example/200" },
  });
  const a2 = syncPerfIssues({
    triage: triage2,
    weeklyBody: renderWeeklyDigest(triage2),
    publishWeekly: true,
    client,
  });
  assert.deepEqual(a2.map((a) => a.type), ["update_weekly_digest", "comment_weekly_digest"]);
  assert.equal(client.issues.length, 1);
  assert.equal(client.issues[0].comments.length, 1);

  // Re-running the same runId does not duplicate the snapshot comment.
  const a3 = syncPerfIssues({
    triage: triage2,
    weeklyBody: renderWeeklyDigest(triage2),
    publishWeekly: true,
    client,
  });
  assert.deepEqual(a3.map((a) => a.type), ["update_weekly_digest"]);
  assert.equal(client.issues[0].comments.length, 1);
});

test("creates deduplicated regression issues on severe degradation and posts recovery once fixed", () => {
  const client = fakeClient();

  // Mild warning only -> NO issue created!
  const mild = triageSuites({
    suites: {
      compiler: { status: "failure", rows: makeSuiteRows("compiler", { "check.corpus": 4500 }) },
    },
    budgets: realBudgets,
    meta: { tier: "fast", sha: "aaaa11111111", date: "2026-12-20" },
  });
  const aMild = syncPerfIssues({ triage: mild, syncRegressions: true, client });
  assert.deepEqual(aMild, []);
  assert.equal(client.issues.length, 0);

  // Severe degradation in compiler -> opens 1 issue with area:performance + bug.
  const severe1 = triageSuites({
    suites: {
      compiler: { status: "failure", rows: makeSuiteRows("compiler", { "check.corpus": 6000 }) },
    },
    budgets: realBudgets,
    meta: { tier: "fast", sha: "bbbb22222222", date: "2026-12-21", runUrl: "https://example/2" },
  });
  const a1 = syncPerfIssues({ triage: severe1, syncRegressions: true, client });
  assert.deepEqual(a1.map((a) => a.type), ["create_regression"]);
  assert.equal(client.issues.length, 1);
  assert.deepEqual(client.issues[0].labels, ["area:performance", "bug"]);

  // Re-running same SHA + same degraded metrics updates body without spamming comments.
  const aDup = syncPerfIssues({ triage: severe1, syncRegressions: true, client });
  assert.deepEqual(aDup.map((a) => a.type), ["update_regression"]);
  assert.equal(client.issues[0].comments.length, 0);

  // Newer SHA still severely degraded updates body and posts 1 follow-up comment.
  const severe2 = triageSuites({
    suites: {
      compiler: { status: "failure", rows: makeSuiteRows("compiler", { "check.corpus": 6200 }) },
    },
    budgets: realBudgets,
    meta: { tier: "fast", sha: "cccc33333333", date: "2026-12-22", runUrl: "https://example/3" },
  });
  const a2 = syncPerfIssues({ triage: severe2, syncRegressions: true, client });
  assert.deepEqual(a2.map((a) => a.type), ["update_regression", "comment_regression"]);
  assert.equal(client.issues[0].comments.length, 1);

  // Recovery posts a single recovery comment and never repeats it on subsequent green runs.
  const clean = triageSuites({
    suites: {
      compiler: { status: "success", rows: makeSuiteRows("compiler") },
    },
    budgets: realBudgets,
    meta: { tier: "fast", sha: "dddd44444444", date: "2026-12-23", runUrl: "https://example/4" },
  });
  const aRec = syncPerfIssues({ triage: clean, syncRegressions: true, client });
  assert.deepEqual(aRec.map((a) => a.type), ["comment_recovery"]);
  assert.equal(client.issues[0].comments.length, 2);

  const aRec2 = syncPerfIssues({ triage: clean, syncRegressions: true, client });
  assert.deepEqual(aRec2, []);
  assert.equal(client.issues[0].comments.length, 2);
});

test("dry-run plans actions without mutating GitHub", () => {
  const client = fakeClient();
  const severe = triageSuites({
    suites: {
      vm: { status: "failure", rows: makeSuiteRows("vm", { "vm.dispatch": 250 }) },
    },
    budgets: realBudgets,
    meta: { tier: "fast", sha: "eeee55555555", date: "2026-12-23" },
  });
  const planned = syncPerfIssues({
    triage: severe,
    weeklyBody: renderWeeklyDigest(severe),
    publishWeekly: true,
    syncRegressions: true,
    dryRun: true,
    client,
  });
  assert.deepEqual(planned.map((a) => a.type), ["create_weekly_digest", "create_regression"]);
  assert.equal(client.issues.length, 0);
});

test("perf.yml references only plan.outputs keys that plan declares", () => {
  const wf = readFileSync(path.join(root, ".github/workflows/perf.yml"), "utf8");
  const outputsMatch = wf.match(/  plan:\n[\s\S]*?\n    outputs:\n((?:      [a-z0-9_]+: .+\n)+)/);
  assert.ok(outputsMatch, "perf.yml missing plan.outputs block");
  const declared = new Set(
    outputsMatch[1]
      .trim()
      .split("\n")
      .map((line) => line.trim().split(":")[0]),
  );
  const referenced = [...wf.matchAll(/needs\.plan\.outputs\.([a-z0-9_]+)/g)].map((m) => m[1]);
  assert.ok(referenced.length > 0);
  for (const key of referenced) {
    assert.ok(declared.has(key), `perf.yml references needs.plan.outputs.${key} which is not in plan.outputs`);
  }
});
