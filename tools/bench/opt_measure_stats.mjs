// Pure statistics, noise classification, independent checksums, and report
// formatting for the #809 / #869 specialization and inlining measurement tool.

/** Computes the median of a non-empty numeric array. */
export const median = (values) => {
  if (!Array.isArray(values) || values.length === 0) {
    throw new Error("median requires at least one sample");
  }
  const sorted = [...values].sort((a, b) => a - b);
  const mid = Math.floor(sorted.length / 2);
  return sorted.length % 2 === 1 ? sorted[mid] : (sorted[mid - 1] + sorted[mid]) / 2;
};

/** Computes percentile p in [0, 100] with linear interpolation. */
export const percentile = (values, p) => {
  const sorted = [...values].sort((a, b) => a - b);
  if (sorted.length === 1) return sorted[0];
  const idx = (p / 100) * (sorted.length - 1);
  const lo = Math.floor(idx);
  const hi = Math.ceil(idx);
  if (lo === hi) return sorted[lo];
  return sorted[lo] + (sorted[hi] - sorted[lo]) * (idx - lo);
};

/** Computes distribution summary: min, median, p25, p75, iqr, mad. */
export const summarizeDistribution = (samples) => {
  if (!Array.isArray(samples) || samples.length === 0) {
    throw new Error("summarizeDistribution requires at least one sample");
  }
  const sorted = [...samples].sort((a, b) => a - b);
  const med = median(sorted);
  const p25 = percentile(sorted, 25);
  const p75 = percentile(sorted, 75);
  const absDevs = sorted.map((v) => Math.abs(v - med));
  return {
    count: sorted.length,
    min: sorted[0],
    median: med,
    max: sorted[sorted.length - 1],
    p25,
    p75,
    iqr: p75 - p25,
    mad: median(absDevs),
  };
};

/**
 * Compares candidate against baseline distributions and distinguishes a
 * material delta from noise (#869 DoD).
 *
 * A change is classified as `within_noise_inconclusive` when the absolute
 * median shift is smaller than the combined noise floor `max(2 * max(madA, madB),
 * iqrA + iqrB, 0.02 * baseline.median)` (or when `baseline.median === 0`).
 */
export const classifyDelta = (baselineSamples, candidateSamples, minRelEffect = 0.02) => {
  const base = summarizeDistribution(baselineSamples);
  const cand = summarizeDistribution(candidateSamples);
  const delta = cand.median - base.median;
  const pct = base.median > 0 ? (delta / base.median) * 100 : 0;
  const ratio = base.median > 0 ? cand.median / base.median : 1;
  const noiseFloor = Math.max(
    2 * Math.max(base.mad, cand.mad),
    base.iqr + cand.iqr,
    Math.abs(base.median) * minRelEffect,
  );
  let verdict = "within_noise_inconclusive";
  if (Math.abs(delta) > noiseFloor) {
    verdict = delta < 0 ? "material_improvement" : "material_regression";
  }
  return {
    baseline: base,
    candidate: cand,
    delta,
    pct,
    ratio,
    noiseFloor,
    verdict,
  };
};

/** Independent JS-computed expected checksum for each #809 / #869 benchmark case. */
export const expectedChecksum = (caseName, seed, iters) => {
  let acc = 0;
  for (let i = 0; i < iters; i++) {
    const x = (seed + i) % 97;
    const tag = (seed + i) % 2;
    switch (caseName) {
      case "formula_closed":
        acc = (acc + 37) | 0;
        break;
      case "formula_known_dynamic":
        acc = (acc + (x * 3 + 7)) | 0;
        break;
      case "formula_runtime":
        acc = (acc + (tag === 0 ? x * 3 + 7 : (x + 2) * 4)) | 0;
        break;
      case "matrix_closed":
        acc = (acc + 46) | 0;
        break;
      case "matrix_known_cb":
        acc = (acc + (((x + 5) * 2 + 1) * 2 + 1)) | 0;
        break;
      case "matrix_opaque_cb":
        acc = (acc + (tag === 0 ? x * 3 + 1 + ((x + 4) * 3 + 1) : x * 5 - 2 + ((x + 4) * 5 - 2))) | 0;
        break;
      case "matrix_declined":
        acc = (acc + 7380) | 0;
        break;
      default:
        throw new Error(`unknown checksum case: ${caseName}`);
    }
  }
  return acc;
};

/** Verifies every target/profile returned the independent expected checksum. */
export const verifyChecksum = (caseName, target, profile, actual, seed, iters) => {
  const expected = expectedChecksum(caseName, seed, iters);
  if (Number(actual) !== expected) {
    throw new Error(
      `${caseName} (${target}/${profile}) checksum mismatch: expected ${expected}, got ${actual} (seed=${seed}, iters=${iters})`,
    );
  }
  return expected;
};

const fmtNum = (n, digits = 2) => (Number.isFinite(n) ? n.toFixed(digits) : "—");

/** Formats a readable Markdown summary of the full #809 / #869 measurement report. */
export const formatMarkdownReport = (report) => {
  const lines = [
    `## Specialization & Inlining Measurement (#809 / #869)`,
    "",
    `- **Revision**: \`${report.meta.gitRev}\` · **Host**: ${report.meta.cpu}`,
    `- **Toolchains**: Node ${report.meta.node}, ${report.meta.go}, ${report.meta.rustc}`,
    `- **Components**: JS \`${report.meta.jsComponentVersion}\`, Go \`${report.meta.goComponentVersion}\``,
    `- **Protocol**: seed=${report.meta.seed}, warmup=${report.meta.warmup}, samples=${report.meta.samples}, startupRuns=${report.meta.startupRuns}, load=${report.meta.loadBefore} -> ${report.meta.loadAfter}`,
    `- **Command**: \`${report.meta.command}\``,
    "",
    "### Runtime & Build Comparison (baseline vs candidate, interleaved within each target)",
    "",
    "| case | target | steady base (us) | steady cand (us) | ratio | verdict | startup base/cand (ms) | build cold/warm (ms) | artifact bytes (base/cand) | runtime allocs (base/cand) | checksum |",
    "| - | - | -: | -: | -: | - | -: | -: | -: | -: | -: |",
  ];

  for (const row of report.cases) {
    for (const target of ["js", "go"]) {
      const t = row.targets[target];
      if (!t) continue;
      const steady = t.steadyComparison;
      const startupBase = fmtNum(t.startup.baseline.median, 2);
      const startupCand = fmtNum(t.startup.candidate.median, 2);
      const buildStr = `${fmtNum(t.buildMs.candidateCold, 0)}/${fmtNum(t.buildMs.candidateWarm, 0)}`;
      const bytesStr = `${t.artifactBytes.baseline}/${t.artifactBytes.candidate}`;
      const allocStr =
        t.runtimeAllocs && t.runtimeAllocs.available
          ? `${t.runtimeAllocs.baseline.allocsPerBatch}/${t.runtimeAllocs.candidate.allocsPerBatch}`
          : "unavailable (V8)";
      lines.push(
        `| \`${row.name}\` | ${target} | ${fmtNum(steady.baseline.median, 1)} | ${fmtNum(steady.candidate.median, 1)} | ${fmtNum(steady.ratio, 2)}x | ${steady.verdict} | ${startupBase}/${startupCand} | ${buildStr} | ${bytesStr} | ${allocStr} | ${row.expectedChecksum} |`,
      );
    }
  }

  lines.push(
    "",
    "### Static IR Shape, Decision Reasons & Evaluator Work",
    "",
    "| workload | target | calls (b->a) | branches (b->a) | closures (b->a) | inferred allocs (b->a) | eval ok/dec | top decline reason | eval wall (ms) | total opt (ms) | eval % | top body calls |",
    "| - | - | -: | -: | -: | -: | -: | - | -: | -: | -: | - |",
  );

  for (const w of report.workloads) {
    const sb = w.shapeBefore;
    const sa = w.shapeAfter;
    const evalPct = w.totalWallMs > 0 ? (w.evalWallMs / w.totalWallMs) * 100 : 0;
    const topBody = w.topBody ? `${w.topBody.body} (${w.topBody.calls})` : "—";
    lines.push(
      `| \`${w.name}\` | ${w.target} | ${sb.pure_calls}->${sa.pure_calls} | ${sb.branches}->${sa.branches} | ${sb.closures}->${sa.closures} | ${sb.inferred_allocations}->${sa.inferred_allocations} | ${w.trialsAccepted}/${w.trialsDeclined} | ${w.topDeclineReason} | ${fmtNum(w.evalWallMs, 2)} | ${fmtNum(w.totalWallMs, 2)} | ${fmtNum(evalPct, 1)}% | ${topBody} |`,
    );
  }

  return lines.join("\n");
};
