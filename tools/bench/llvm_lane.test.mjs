import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { classifyComparison, formatMarkdownSummary, verifyChecksum } from "./llvm_lane.mjs";

const here = path.dirname(fileURLToPath(import.meta.url));

test("frozen LLVM benchmark manifest covers every workload and Go counterpart", () => {
  const dir = path.join(here, "llvm");
  const manifest = JSON.parse(readFileSync(path.join(dir, "workloads.json"), "utf8"));
  assert.equal(manifest.uncertaintyRule.minPairs >= 5, true);
  assert.equal(manifest.workloads.length >= 6, true);
  const control = manifest.workloads.find((w) => w.name === "control_probe");
  assert.equal(control?.expectedStdout, "15158\n");
  const suspend = manifest.workloads.find((w) => w.name === "suspend_pressure");
  assert.equal(suspend?.llvmExpected, "refused");

  for (const w of manifest.workloads) {
    assert.ok(existsSync(path.join(dir, w.flick)), `missing ${w.flick}`);
    assert.ok(existsSync(path.join(dir, w.goDir, "main.go")), `missing ${w.goDir}/main.go`);
  }
});

test("classifyComparison requires simultaneous time and peak RSS wins outside noise", () => {
  const rule = { relativeNoiseBand: 0.05, maxSpreadRatio: 0.25 };

  // Both faster and lower peak RSS outside 5% noise band -> win.
  const win = classifyComparison(
    { wallMedianMs: 4.0, wallSpreadMs: 0.2, maxRssKb: 1600 },
    { wallMedianMs: 10.0, wallSpreadMs: 0.5, maxRssKb: 4200 },
    rule,
  );
  assert.equal(win.verdict, "win");

  // Faster wall time, but higher peak RSS -> loss (never combines partial wins).
  const rssLoss = classifyComparison(
    { wallMedianMs: 4.0, wallSpreadMs: 0.2, maxRssKb: 6000 },
    { wallMedianMs: 10.0, wallSpreadMs: 0.5, maxRssKb: 4200 },
    rule,
  );
  assert.equal(rssLoss.verdict, "loss");

  // Within noise band on both -> tie.
  const tie = classifyComparison(
    { wallMedianMs: 9.8, wallSpreadMs: 0.3, maxRssKb: 4100 },
    { wallMedianMs: 10.0, wallSpreadMs: 0.3, maxRssKb: 4200 },
    rule,
  );
  assert.equal(tie.verdict, "tie");

  // Excessive spread -> noisy.
  const noisy = classifyComparison(
    { wallMedianMs: 4.0, wallSpreadMs: 1.5, maxRssKb: 1600 },
    { wallMedianMs: 10.0, wallSpreadMs: 0.3, maxRssKb: 4200 },
    rule,
  );
  assert.equal(noisy.verdict, "noisy");
});

test("verifyChecksum rejects mismatched stdout and formatMarkdownSummary renders all statuses", () => {
  assert.doesNotThrow(() => verifyChecksum("control_probe", "llvmNative", "15158\n", "15158\n"));
  assert.throws(
    () => verifyChecksum("control_probe", "llvmNative", "99999\n", "15158\n"),
    /checksum mismatch/,
  );

  const md = formatMarkdownSummary({
    rows: [
      {
        name: "control_probe",
        comparison: { verdict: "win", wallRatio: 0.4, rssRatio: 0.35 },
        lanes: {
          manualGo: { status: "passed", run: { wallMedianMs: 10, maxRssKb: 4000 } },
          flickGo: { status: "passed", run: { wallMedianMs: 12, maxRssKb: 4400 } },
          vmEngineOn: { status: "passed", run: { wallMedianMs: 50, maxRssKb: 12000 } },
          llvmNative: { status: "passed", run: { wallMedianMs: 4, maxRssKb: 1400 } },
        },
      },
      {
        name: "suspend_pressure",
        comparison: null,
        lanes: {
          manualGo: { status: "passed", run: { wallMedianMs: 2, maxRssKb: 3800 } },
          flickGo: { status: "passed", run: { wallMedianMs: 3, maxRssKb: 4100 } },
          vmEngineOn: { status: "passed", run: { wallMedianMs: 8, maxRssKb: 11000 } },
          llvmNative: { status: "refused" },
        },
      },
    ],
  });
  assert.match(md, /control_probe/);
  assert.match(md, /\| win \|/);
  assert.match(md, /\| refused \|/);
});
