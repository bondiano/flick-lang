import assert from "node:assert/strict";

export function combineReports(reports) {
  const combined = { seed: 42, passed: 0, failed: 0, tests: [] };
  for (const report of reports) {
    assert.equal(report.seed, combined.seed);
    assert.equal(report.failed, 0);
    assert.equal(report.passed, report.tests.length, "each release batch must account for its own assertions");
    combined.passed += report.passed;
    combined.failed += report.failed;
    combined.tests.push(...report.tests);
  }
  return combined;
}

export function validateReport(report, label) {
  assert.equal(report.seed, 42);
  // Update this deliberately when adding or removing language assertions.
  const expected = 870;
  assert.equal(report.tests.length, expected, "the full corpus must execute");
  assert.equal(new Set(report.tests.map(test => test.name)).size, expected, "assertions must be distinct");
  assert.equal(report.passed, expected);
  assert.equal(report.failed, 0);
  assert.ok(report.tests.every(test => test.status === "passed"), `${label}: ${JSON.stringify(report)}`);
}
