import assert from "node:assert/strict";
import test from "node:test";
import { combineReports, validateReport } from "./report.mjs";

const complete = () => ({
  seed: 42, passed: 873, failed: 0,
  tests: Array.from({ length: 873 }, (_, i) => ({ name: `assertion-${i}`, status: "passed" })),
});

test("the complete independent corpus is accepted", () => {
  assert.doesNotThrow(() => validateReport(complete(), "effect-debug"));
});

test("release batches reproduce the single debug report in module order", () => {
  const report = complete();
  const first = { ...report, passed: 400, tests: report.tests.slice(0, 400) };
  const second = { ...report, passed: 473, tests: report.tests.slice(400) };
  assert.deepEqual(combineReports([first, second]), report);
  assert.throws(() => combineReports([first, { ...second, seed: 1 }]));
  assert.throws(() => combineReports([{ ...first, passed: 431 }, { ...second, passed: 431 }]));
  assert.throws(() => combineReports([first, { ...second, failed: 1 }]));
});

test("a uniformly truncated corpus is refused", () => {
  const report = complete();
  report.tests = report.tests.slice(0, 1);
  report.passed = 1;
  assert.throws(() => validateReport(report, "effect-debug"));
});

test("the corpus without the four matcher cases is refused", () => {
  const report = complete();
  report.tests = report.tests.slice(0, 736);
  report.passed = 736;
  assert.throws(() => validateReport(report, "effect-debug"));
});

test("the previous corpus without the five record cases is refused", () => {
  const report = complete();
  report.tests = report.tests.slice(0, 759);
  report.passed = report.tests.length;
  assert.throws(() => validateReport(report, "effect-debug"), /the full corpus must execute/);
});

test("the previous corpus without the two computed service row cases is refused", () => {
  const report = complete();
  report.tests = report.tests.slice(0, 764);
  report.passed = report.tests.length;
  assert.throws(() => validateReport(report, "effect-debug"), /the full corpus must execute/);
});

test("the previous corpus without the four computed error row cases is refused", () => {
  const report = complete();
  report.tests = report.tests.slice(0, 766);
  report.passed = report.tests.length;
  assert.throws(() => validateReport(report, "effect-debug"), /the full corpus must execute/);
});

test("the previous corpus without the thirteen equality, stream, and mutation cases is refused", () => {
  const report = complete();
  report.tests = report.tests.slice(0, 770);
  report.passed = report.tests.length;
  assert.throws(() => validateReport(report, "effect-debug"), /the full corpus must execute/);
});

test("the previous corpus without the twelve ownership and mutable-spread cases is refused", () => {
  const report = complete();
  report.tests = report.tests.slice(0, 783);
  report.passed = report.tests.length;
  assert.throws(() => validateReport(report, "effect-debug"), /the full corpus must execute/);
});

test("the previous corpus without the certified-dictionary case is refused", () => {
  const report = complete();
  report.tests = report.tests.slice(0, 795);
  report.passed = report.tests.length;
  assert.throws(() => validateReport(report, "effect-debug"), /the full corpus must execute/);
});

test("the previous corpus without the eight quantified std container cases is refused", () => {
  const report = complete();
  report.tests = report.tests.slice(0, 796);
  report.passed = report.tests.length;
  assert.throws(() => validateReport(report, "effect-debug"), /the full corpus must execute/);
});

test("the previous corpus without the three erased witness cases is refused", () => {
  const report = complete();
  report.tests = report.tests.slice(0, 804);
  report.passed = report.tests.length;
  assert.throws(() => validateReport(report, "effect-debug"), /the full corpus must execute/);
});

test("the previous corpus without the nine recursive ADT cases is refused", () => {
  const report = complete();
  report.tests = report.tests.slice(0, 807);
  report.passed = report.tests.length;
  assert.throws(() => validateReport(report, "effect-debug"), /the full corpus must execute/);
});

test("the previous corpus without the three typed Go function signature cases is refused", () => {
  const report = complete();
  report.tests = report.tests.slice(0, 816);
  report.passed = report.tests.length;
  assert.throws(() => validateReport(report, "effect-debug"), /the full corpus must execute/);
});

test("the previous corpus without the four ComposeT cases is refused", () => {
  const report = complete();
  report.tests = report.tests.slice(0, 819);
  report.passed = report.tests.length;
  assert.throws(() => validateReport(report, "effect-debug"), /the full corpus must execute/);
});

test("the previous corpus without the three Int and Int64 bit-op cases is refused", () => {
  const report = complete();
  report.tests = report.tests.slice(0, 823);
  report.passed = report.tests.length;
  assert.throws(() => validateReport(report, "effect-debug"), /the full corpus must execute/);
});

test("the previous corpus without the three quantified canonicalization cases is refused", () => {
  const report = complete();
  report.tests = report.tests.slice(0, 826);
  report.passed = report.tests.length;
  assert.throws(() => validateReport(report, "effect-debug"), /the full corpus must execute/);
});

test("the previous corpus without the owned handoff case is refused", () => {
  const report = complete();
  report.tests = report.tests.slice(0, 838);
  report.passed = report.tests.length;
  assert.throws(() => validateReport(report, "effect-debug"), /the full corpus must execute/);
});

test("the previous corpus without the punning, if-branch record and optional-field cases is refused", () => {
  const report = complete();
  report.tests = report.tests.slice(0, 839);
  report.passed = report.tests.length;
  assert.throws(() => validateReport(report, "effect-debug"), /the full corpus must execute/);
});

test("the previous corpus without the four ownership handoff cases is refused", () => {
  const report = complete();
  report.tests = report.tests.slice(0, 858);
  report.passed = report.tests.length;
  assert.throws(() => validateReport(report, "effect-debug"), /the full corpus must execute/);
});

test("the previous corpus without the first-turn handoff case is refused", () => {
  const report = complete();
  report.tests = report.tests.slice(0, 863);
  report.passed = report.tests.length;
  assert.throws(() => validateReport(report, "effect-debug"), /the full corpus must execute/);
});

test("the previous corpus without the six keyed view cases is refused", () => {
  const report = complete();
  report.tests = report.tests.slice(0, 864);
  report.passed = report.tests.length;
  assert.throws(() => validateReport(report, "effect-debug"), /the full corpus must execute/);
});

test("the previous corpus without cross-module specialization is refused", () => {
  const report = complete();
  report.tests = report.tests.slice(0, 870);
  report.passed = report.tests.length;
  assert.throws(() => validateReport(report, "effect-debug"), /the full corpus must execute/);
});

test("the previous corpus without the record projection and List.group_on cases is refused", () => {
  const report = complete();
  report.tests = report.tests.slice(0, 871);
  report.passed = report.tests.length;
  assert.throws(() => validateReport(report, "effect-debug"), /the full corpus must execute/);
});

test("repeating one passing assertion cannot replace the corpus", () => {
  const report = complete();
  report.tests.fill(report.tests[0]);
  assert.throws(() => validateReport(report, "rt-release"));
});

test("a failed assertion is refused", () => {
  const report = complete();
  report.tests[0].status = "failed";
  report.passed -= 1;
  report.failed = 1;
  assert.throws(() => validateReport(report, "rt-debug"));
});
