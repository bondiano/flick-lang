import assert from "node:assert/strict";
import { test } from "node:test";

import {
  classifyDelta,
  expectedChecksum,
  formatMarkdownReport,
  median,
  summarizeDistribution,
  verifyChecksum,
} from "./opt_measure_stats.mjs";

test("median and summarizeDistribution handle odd and even sample sizes", () => {
  assert.equal(median([10, 2, 6]), 6);
  assert.equal(median([10, 2, 6, 4]), 5);
  const s = summarizeDistribution([100, 102, 98, 101, 99]);
  assert.equal(s.min, 98);
  assert.equal(s.median, 100);
  assert.equal(s.max, 102);
  assert.equal(s.iqr, 2);
  assert.equal(s.mad, 1);
});

test("classifyDelta separates material changes from within-noise outcomes", () => {
  const improved = classifyDelta([100, 101, 99, 100, 102], [40, 41, 39, 40, 41]);
  assert.equal(improved.verdict, "material_improvement");
  assert.ok(improved.ratio < 0.5);

  const regressed = classifyDelta([50, 51, 49, 50, 50], [80, 81, 79, 80, 82]);
  assert.equal(regressed.verdict, "material_regression");
  assert.ok(regressed.ratio > 1.5);

  const noisy = classifyDelta([100, 115, 85, 105, 95], [98, 112, 88, 103, 97]);
  assert.equal(noisy.verdict, "within_noise_inconclusive");
});

test("expectedChecksum and verifyChecksum independently check all #809 / #869 cases", () => {
  assert.equal(expectedChecksum("formula_closed", 7, 10), 370);
  assert.equal(expectedChecksum("matrix_closed", 7, 10), 460);
  assert.equal(expectedChecksum("matrix_declined", 7, 2), 14760);
  // formula_known_dynamic for seed=0, iters=3: x=0,1,2 -> 7 + 10 + 13 = 30.
  assert.equal(expectedChecksum("formula_known_dynamic", 0, 3), 30);
  // formula_runtime for seed=0, iters=2: (tag=0,x=0 -> 7) + (tag=1,x=1 -> 12) = 19.
  assert.equal(expectedChecksum("formula_runtime", 0, 2), 19);
  assert.equal(verifyChecksum("formula_closed", "js", "release", 370, 7, 10), 370);
  assert.throws(() => verifyChecksum("formula_closed", "go", "release", 371, 7, 10), /checksum mismatch/);
});

test("formatMarkdownReport distinguishes inferred IR allocations from unavailable JS runtime allocs", () => {
  const md = formatMarkdownReport({
    meta: {
      gitRev: "deadbeef",
      cpu: "Test CPU",
      node: "v24.0.0",
      go: "go1.27",
      rustc: "rustc 1.90",
      jsComponentVersion: "0.3.0",
      goComponentVersion: "0.3.0",
      seed: 7,
      warmup: 2,
      samples: 5,
      startupRuns: 3,
      loadBefore: "0.1 0.1 0.1",
      loadAfter: "0.2 0.2 0.2",
      command: "node tools/bench/opt_measure.mjs flick",
    },
    cases: [
      {
        name: "formula_closed",
        expectedChecksum: 370,
        targets: {
          js: {
            buildMs: { candidateCold: 120, candidateWarm: 40 },
            artifactBytes: { baseline: 4000, candidate: 1200 },
            startup: {
              baseline: { median: 35.1 },
              candidate: { median: 28.4 },
            },
            steadyComparison: classifyDelta([100, 101, 99], [10, 11, 9]),
            runtimeAllocs: { available: false },
          },
          go: {
            buildMs: { candidateCold: 800, candidateWarm: 250 },
            artifactBytes: { baseline: 2800000, candidate: 2400000 },
            startup: {
              baseline: { median: 3.2 },
              candidate: { median: 2.1 },
            },
            steadyComparison: classifyDelta([50, 51, 49], [5, 5, 6]),
            runtimeAllocs: {
              available: true,
              baseline: { allocsPerBatch: 1200 },
              candidate: { allocsPerBatch: 0 },
            },
          },
        },
      },
    ],
    workloads: [
      {
        name: "formula_closed",
        target: "go",
        shapeBefore: { pure_calls: 12, branches: 3, closures: 2, inferred_allocations: 6 },
        shapeAfter: { pure_calls: 1, branches: 0, closures: 1, inferred_allocations: 0 },
        trialsAccepted: 4,
        trialsDeclined: 1,
        topDeclineReason: "dynamic_read (1)",
        evalWallMs: 0.42,
        totalWallMs: 3.1,
        topBody: { body: "Main.eval", calls: 7 },
      },
    ],
  });
  assert.match(md, /unavailable \(V8\)/);
  assert.match(md, /1200\/0/);
  assert.match(md, /inferred allocs \(b->a\)/);
  assert.match(md, /Main\.eval \(7\)/);
});
