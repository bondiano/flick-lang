// Paired statistical report & honest classification for build-pairs (#2547).
//
// Reads JSONL output from `run.mjs` (or accepts parsed records in tests),
// computes medians, p90/max tails, uncertainty (min-max spread / MAD), paired
// Flick/Go ratios, and classifies every row honestly without calling losses
// or inconclusive rows parity.
import { readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { checkCacheSymmetry } from "./measure.mjs";

export function quantile(sorted, q) {
  if (sorted.length === 0) return null;
  const idx = Math.min(sorted.length - 1, Math.max(0, Math.ceil(sorted.length * q) - 1));
  return sorted[idx];
}

export function summarizeNumbers(values) {
  const valid = values.filter((v) => typeof v === "number" && Number.isFinite(v)).sort((a, b) => a - b);
  if (valid.length === 0) {
    return { n: 0, median: null, p90: null, min: null, max: null, spreadRatio: null, mad: null };
  }
  const mid = Math.floor(valid.length / 2);
  const median = valid.length % 2 === 1 ? valid[mid] : (valid[mid - 1] + valid[mid]) / 2;
  const p90 = quantile(valid, 0.9);
  const min = valid[0];
  const max = valid[valid.length - 1];
  const devs = valid.map((v) => Math.abs(v - median)).sort((a, b) => a - b);
  const dMid = Math.floor(devs.length / 2);
  const mad = devs.length % 2 === 1 ? devs[dMid] : (devs[dMid - 1] + devs[dMid]) / 2;
  const spreadRatio = median > 0 ? (max - min) / median : 0;
  return { n: valid.length, median, p90, min, max, spreadRatio, mad };
}

/**
 * Classifies one `(workload, scenario)` pair of Flick vs Go samples.
 * Rules (predeclared, honest):
 *  - Any invalid sample or cache asymmetry -> `invalid`
 *  - Any unsupported Flick native sample -> `unsupported`
 *  - High spread (`> maxSpreadRatio`) or too few paired samples (`< minPairs`) -> `inconclusive`
 *  - Paired wall ratio `< 1 - noiseBand` -> `win`
 *  - Paired wall ratio `> 1 + noiseBand` -> `loss` (NEVER called parity!)
 *  - Within `[1 - noiseBand, 1 + noiseBand]` -> `parity`
 */
export function classifyPairedRow(flickSamples, goSamples, opts = {}) {
  const noiseBand = opts.noiseBand ?? 0.05;
  const maxSpreadRatio = opts.maxSpreadRatio ?? 0.35;
  const minPairs = opts.minPairs ?? 2;

  const byRoundF = new Map(flickSamples.map((s) => [s.round, s]));
  const byRoundG = new Map(goSamples.map((s) => [s.round, s]));
  const rounds = [...new Set([...byRoundF.keys(), ...byRoundG.keys()])].sort((a, b) => a - b);

  const reasons = [];
  let hasUnsupported = false;
  let hasInvalid = false;
  const pairedRatios = [];
  const flickWalls = [];
  const goWalls = [];
  const flickRss = [];
  const goRss = [];
  const flickCpu = [];
  const goCpu = [];

  for (const r of rounds) {
    const f = byRoundF.get(r);
    const g = byRoundG.get(r);
    if (!f || !g) {
      hasInvalid = true;
      reasons.push(`round ${r}: missing paired lane`);
      continue;
    }
    const symErr = checkCacheSymmetry(f, g);
    if (symErr) {
      hasInvalid = true;
      reasons.push(`round ${r}: ${symErr}`);
      continue;
    }
    if (f.status === "unsupported") {
      hasUnsupported = true;
      reasons.push(`round ${r}: ${f.reason || "native lane unsupported"}`);
      continue;
    }
    if (f.status !== "ok" || g.status !== "ok") {
      hasInvalid = true;
      if (f.status !== "ok") reasons.push(`round ${r} flick: ${f.reason || f.status}`);
      if (g.status !== "ok") reasons.push(`round ${r} go: ${g.reason || g.status}`);
      continue;
    }
    flickWalls.push(f.wallMs);
    goWalls.push(g.wallMs);
    if (f.peakRssBytes != null) flickRss.push(f.peakRssBytes);
    if (g.peakRssBytes != null) goRss.push(g.peakRssBytes);
    if (f.cpuMs != null) flickCpu.push(f.cpuMs);
    if (g.cpuMs != null) goCpu.push(g.cpuMs);
    if (g.wallMs > 0) pairedRatios.push(f.wallMs / g.wallMs);
  }

  const flickStats = summarizeNumbers(flickWalls);
  const goStats = summarizeNumbers(goWalls);
  const ratioStats = summarizeNumbers(pairedRatios);
  const flickRssStats = summarizeNumbers(flickRss);
  const goRssStats = summarizeNumbers(goRss);
  const flickCpuStats = summarizeNumbers(flickCpu);
  const goCpuStats = summarizeNumbers(goCpu);

  let verdict;
  if (hasInvalid) {
    verdict = "invalid";
  } else if (hasUnsupported) {
    verdict = "unsupported";
  } else if (pairedRatios.length < minPairs) {
    verdict = "inconclusive";
    reasons.push(`only ${pairedRatios.length} paired sample(s); need >= ${minPairs} to declare win/parity/loss`);
  } else if (
    (flickStats.spreadRatio ?? 0) > maxSpreadRatio ||
    (goStats.spreadRatio ?? 0) > maxSpreadRatio
  ) {
    verdict = "inconclusive";
    reasons.push(
      `noise exceeded spread ceiling ${maxSpreadRatio}: flick=${(flickStats.spreadRatio ?? 0).toFixed(2)}, go=${(goStats.spreadRatio ?? 0).toFixed(2)}`,
    );
  } else if (ratioStats.median < 1 - noiseBand) {
    verdict = "win";
  } else if (ratioStats.median > 1 + noiseBand) {
    verdict = "loss";
  } else {
    verdict = "parity";
  }

  return {
    verdict,
    reasons,
    pairs: pairedRatios.length,
    ratioMedian: ratioStats.median,
    ratioRange: ratioStats.n > 0 ? [ratioStats.min, ratioStats.max] : null,
    flick: {
      wall: flickStats,
      cpu: flickCpuStats,
      rss: flickRssStats,
      artifactSha256: flickSamples.find((s) => s.artifactSha256)?.artifactSha256 ?? null,
    },
    go: {
      wall: goStats,
      cpu: goCpuStats,
      rss: goRssStats,
      artifactSha256: goSamples.find((s) => s.artifactSha256)?.artifactSha256 ?? null,
    },
  };
}

export function buildReport(records, opts = {}) {
  const env = records.find((r) => r.type === "environment") ?? null;
  const samples = records.filter((r) => r.type === "sample");
  const groups = new Map();
  for (const s of samples) {
    const key = `${s.workload}::${s.scenario}::${s.sessionMode}`;
    if (!groups.has(key)) groups.set(key, { workload: s.workload, scenario: s.scenario, sessionMode: s.sessionMode, flick: [], go: [] });
    groups.get(key)[s.lane].push(s);
  }
  const rows = [];
  for (const g of groups.values()) {
    rows.push({
      workload: g.workload,
      scenario: g.scenario,
      sessionMode: g.sessionMode,
      ...classifyPairedRow(g.flick, g.go, opts),
    });
  }
  return { environment: env, rows };
}

function fmtMs(stats) {
  if (!stats || stats.median == null) return "—";
  return `${stats.median.toFixed(1)} ms (p90 ${stats.p90.toFixed(1)}, ±${stats.mad.toFixed(1)})`;
}

function fmtMib(stats) {
  if (!stats || stats.median == null) return "—";
  return `${(stats.median / (1024 * 1024)).toFixed(1)} MiB`;
}

export function formatMarkdownReport(report) {
  const lines = [];
  lines.push("# Paired Build Benchmark: `flick build --target native` vs `go build`");
  lines.push("");
  if (report.environment) {
    const e = report.environment;
    lines.push(
      `- **Host:** ${e.platform}/${e.arch} (${e.cpu || "unknown"}, ${e.logicalCpus} CPUs, jobs=${e.jobs}, osCache=${e.osCachePolicy})`,
    );
    lines.push(`- **Toolchains:** Go=${e.goVersion || "missing"}, Clang=${e.clangVersion || "missing"}, Profile=${e.profile}`);
    if (e.reproduceCommand) lines.push(`- **Reproduce:** \`${e.reproduceCommand}\``);
    lines.push("");
  }
  lines.push("| Workload | Scenario | Flick Wall | Go Wall | Ratio (Flick/Go) | Flick RSS | Go RSS | Verdict |");
  lines.push("| --- | --- | ---: | ---: | ---: | ---: | ---: | --- |");
  for (const row of report.rows) {
    const ratio = row.ratioMedian != null ? `${row.ratioMedian.toFixed(2)}x` : "—";
    const note = row.reasons.length > 0 && row.verdict !== "win" && row.verdict !== "parity"
      ? `${row.verdict} (${row.reasons[0]})`
      : row.verdict;
    lines.push(
      `| ${row.workload} | ${row.scenario} | ${fmtMs(row.flick.wall)} | ${fmtMs(row.go.wall)} | ${ratio} | ${fmtMib(row.flick.rss)} | ${fmtMib(row.go.rss)} | ${note} |`,
    );
  }
  return lines.join("\n") + "\n";
}

function main() {
  const args = process.argv.slice(2);
  const asJson = args.includes("--json");
  const file = args.find((a) => !a.startsWith("-"));
  if (!file) {
    console.error("usage: node tools/perf/build-pairs/report.mjs <results.jsonl> [--json]");
    process.exit(2);
  }
  const records = readFileSync(file, "utf8")
    .split("\n")
    .map((l) => l.trim())
    .filter(Boolean)
    .map((l) => JSON.parse(l));
  const report = buildReport(records);
  if (asJson) {
    console.log(JSON.stringify(report, null, 2));
  } else {
    console.log(formatMarkdownReport(report));
  }
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  main();
}
