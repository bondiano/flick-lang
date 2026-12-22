// Aggregate parallel perf suite artifacts and classify severe degradations
// against tools/perf/budgets.json (and optional prior measurements).
//
//   node tools/perf/triage.mjs --results-dir <dir> --tier fast|full \
//     --status compiler=success --status vm=success ... \
//     --out-json target/perf-triage.json --out-perf target/perf.json \
//     --out-summary target/perf-summary.md --out-weekly target/perf-weekly.md
import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

import { budgetOn, failure, METRICS, slack, SUITES } from "./metrics.mjs";
import {
  ALL_AREAS,
  EXTRA_AREAS,
  formatNum,
  renderStepSummary,
  renderWeeklyDigest,
} from "./render.mjs";

export {
  ALL_AREAS,
  EXTRA_AREAS,
  regressionFingerprint,
  renderRegressionIssue,
  renderStepSummary,
  renderWeeklyDigest,
  renderWeeklySnapshotComment,
  REPRO_COMMANDS,
} from "./render.mjs";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../..");

/**
 * Severe degradation threshold beyond a metric's budget+tolerance limit:
 * - Zero-tolerance deterministic counters (`count`): >= 5% (at least +1) for lower-is-better,
 *   or ANY drop below budget for higher-is-better (`native_calls`).
 * - Zero-tolerance scaling ratios (`x`, e.g. `build.scaling.ratio`): any breach past budget.
 * - Binary sizes (`bytes`): +10% past budget*(1+tolerance).
 * - Timed/throughput/memory metrics (`tolerance > 0`): 25% worse than the tolerated limit.
 */
export function severeLimitFor(metric, effectiveBudget) {
  if (!effectiveBudget || effectiveBudget.budget === null || effectiveBudget.budget === undefined) {
    return null;
  }
  const def = METRICS[metric];
  if (!def) return null;
  const { unit, better } = def;
  const { budget, tolerance = 0 } = effectiveBudget;

  if (tolerance === 0) {
    if (better === "higher") return budget;
    if (unit === "count") return Math.max(budget + 1, budget * 1.05);
    return budget;
  }

  const limit = better === "lower" ? budget * (1 + tolerance) : budget * (1 - tolerance);
  if (unit === "bytes") return limit * 1.10;
  return better === "lower" ? limit * 1.25 : limit * 0.75;
}

function pctChange(from, to) {
  if (!Number.isFinite(from) || !Number.isFinite(to) || from === 0) return null;
  return Math.round(((to - from) / Math.abs(from)) * 1000) / 10;
}

/** Classify a single measured metric into ok | improved | info | warning | severe. */
export function classifyMetric(metric, value, budgetEntry, { cpu = "", previousValue = null } = {}) {
  const def = METRICS[metric];
  if (!def) {
    return {
      metric,
      value,
      unit: "",
      better: "lower",
      budget: null,
      tolerance: 0,
      runner: null,
      limit: null,
      severeLimit: null,
      severity: "severe",
      reason: `unknown metric \`${metric}\``,
      previousValue,
      prevDeltaPct: null,
      budgetDeltaPct: null,
    };
  }
  const { unit, better } = def;
  const effective = budgetEntry ? budgetOn(budgetEntry, cpu) : null;
  const budget = effective?.budget ?? null;
  const tolerance = effective?.tolerance ?? 0;
  const runner = effective?.runner ?? null;
  const limit =
    budget === null
      ? null
      : better === "lower"
        ? budget * (1 + tolerance)
        : budget * (1 - tolerance);
  const severeLimit = severeLimitFor(metric, effective);
  const prevDeltaPct = Number.isFinite(previousValue) ? pctChange(previousValue, value) : null;
  const budgetDeltaPct = budget !== null ? pctChange(budget, value) : null;

  if (!Number.isFinite(value)) {
    return {
      metric,
      value: null,
      unit,
      better,
      budget,
      tolerance,
      runner,
      limit,
      severeLimit,
      severity: "severe",
      reason: `${metric} was not measured`,
      previousValue,
      prevDeltaPct: null,
      budgetDeltaPct: null,
    };
  }

  if (budget === null) {
    return {
      metric,
      value,
      unit,
      better,
      budget: null,
      tolerance,
      runner,
      limit: null,
      severeLimit: null,
      severity: "info",
      reason: null,
      previousValue,
      prevDeltaPct,
      budgetDeltaPct: null,
    };
  }

  const budgetFailure = failure(metric, value, effective);
  const pastSevere =
    severeLimit !== null &&
    (better === "lower" ? value > severeLimit : value < severeLimit);
  const sharpDropVsPrev =
    prevDeltaPct !== null &&
    (better === "lower" ? prevDeltaPct >= 35 : prevDeltaPct <= -35);

  let severity = "ok";
  let reason = null;
  if (budgetFailure) {
    if (pastSevere || sharpDropVsPrev) {
      severity = "severe";
      reason = `${budgetFailure} (severe threshold: ${formatNum(severeLimit)} ${unit})`;
    } else {
      severity = "warning";
      reason = budgetFailure;
    }
  } else {
    const slackNote = slack(metric, value, effective);
    if (slackNote) {
      severity = "improved";
      reason = slackNote;
    }
  }

  return {
    metric,
    value,
    unit,
    better,
    budget,
    tolerance,
    runner,
    limit,
    severeLimit,
    severity,
    reason,
    previousValue,
    prevDeltaPct,
    budgetDeltaPct,
  };
}

/**
 * Evaluate all areas (budgeted metric suites + non-budgeted suites such as
 * `scaling-and-size` and `bench`) into a unified structured triage object.
 */
export function triageSuites({ suites = {}, budgets = {}, previousValues = {}, meta = {} } = {}) {
  const areas = {};
  const mergedRows = [];
  const severeAreas = [];
  const warningMetrics = [];
  const severeMetrics = [];
  const slackMetrics = [];

  for (const area of ALL_AREAS) {
    const input = suites[area] ?? { status: "skipped", rows: [], errors: [], environment: null };
    const status = input.status ?? "skipped";
    const cpu = input.environment?.cpu ?? "";

    if (status === "skipped") {
      areas[area] = {
        area,
        status: "skipped",
        cpu,
        environment: input.environment ?? null,
        metrics: [],
        severe: [],
        warnings: [],
        slack: [],
        suiteErrors: [],
        hasSevere: false,
      };
      continue;
    }

    if (Object.hasOwn(SUITES, area)) {
      // no result file at all is one failure of the suite, not one of each metric
      const measured = input.rows !== null;
      const valueByMetric = new Map((input.rows ?? []).map((r) => [r.metric, r.value]));
      const metrics = [];
      const severe = [];
      const warnings = [];
      const areaSlack = [];

      for (const metric of measured ? SUITES[area] : []) {
        const value = valueByMetric.has(metric) ? valueByMetric.get(metric) : NaN;
        const classified = classifyMetric(metric, value, budgets[metric], {
          cpu,
          previousValue: previousValues[metric] ?? null,
        });
        metrics.push(classified);
        if (Number.isFinite(value)) mergedRows.push({ metric, value, unit: classified.unit });
        if (classified.severity === "severe") {
          severe.push(classified);
          severeMetrics.push({ area, ...classified });
        } else if (classified.severity === "warning") {
          warnings.push(classified);
          warningMetrics.push({ area, ...classified });
        } else if (classified.severity === "improved") {
          areaSlack.push(classified);
          slackMetrics.push({ area, ...classified });
        }
      }

      const knownMetricNames = new Set(SUITES[area]);
      const suiteErrors = (input.errors ?? []).filter((msg) => !knownMetricNames.has(String(msg).split(" ")[0]));
      if (!measured) {
        suiteErrors.push(`no metric results of \`${area}\` were found`);
      } else if (status === "failure" && severe.length === 0 && warnings.length === 0 && suiteErrors.length === 0) {
        suiteErrors.push(`job \`${area}\` failed without writing metric results`);
      }

      const hasSevere = severe.length > 0 || suiteErrors.length > 0;
      if (hasSevere) severeAreas.push(area);

      areas[area] = {
        area,
        status,
        cpu,
        environment: input.environment ?? null,
        metrics,
        severe,
        warnings,
        slack: areaSlack,
        suiteErrors,
        hasSevere,
      };
    } else {
      const suiteErrors = [...(input.errors ?? [])];
      if (status === "failure" && suiteErrors.length === 0) suiteErrors.push(`suite \`${area}\` failed`);
      const hasSevere = status === "failure" || suiteErrors.length > 0;
      if (hasSevere) severeAreas.push(area);
      areas[area] = {
        area,
        status,
        cpu,
        environment: input.environment ?? null,
        metrics: [],
        severe: [],
        warnings: [],
        slack: [],
        suiteErrors,
        summaryMarkdown: input.summaryMarkdown ?? "",
        hasSevere,
      };
    }
  }

  return {
    meta: {
      tier: meta.tier ?? "fast",
      sha: meta.sha ?? "",
      ref: meta.ref ?? "",
      runUrl: meta.runUrl ?? "",
      runId: meta.runId ?? "",
      date: meta.date ?? new Date().toISOString().slice(0, 10),
    },
    areas,
    mergedRows,
    severeAreas,
    counts: {
      measured: mergedRows.length,
      severe: severeMetrics.length,
      warnings: warningMetrics.length,
      slack: slackMetrics.length,
      severeAreas: severeAreas.length,
    },
    severeMetrics,
    warningMetrics,
    slackMetrics,
  };
}

function readJsonIfExists(filePath, fallback) {
  if (!filePath || !existsSync(filePath)) return fallback;
  return JSON.parse(readFileSync(filePath, "utf8"));
}

export function loadSuitesFromDir(resultsDir, statusMap) {
  const suites = {};
  for (const area of ALL_AREAS) {
    const status = statusMap[area] ?? "skipped";
    if (Object.hasOwn(SUITES, area)) {
      suites[area] = {
        status,
        rows: readJsonIfExists(path.join(resultsDir, `perf-${area}.json`), null),
        errors: readJsonIfExists(path.join(resultsDir, `perf-${area}-errors.json`), []),
        environment: readJsonIfExists(path.join(resultsDir, `perf-${area}-environment.json`), null),
      };
    } else {
      const meta = readJsonIfExists(path.join(resultsDir, `${area}.json`), null);
      const mdPath = path.join(resultsDir, `${area}.md`);
      suites[area] = {
        status,
        rows: [],
        errors: meta?.errors ?? [],
        environment: meta?.environment ?? null,
        summaryMarkdown: existsSync(mdPath) ? readFileSync(mdPath, "utf8") : "",
      };
    }
  }
  return suites;
}

function parseArgs(argv) {
  const opts = {
    resultsDir: path.join(root, "target"),
    budgetsPath: path.join(root, "tools/perf/budgets.json"),
    previousPath: "",
    tier: "fast",
    sha: process.env.GITHUB_SHA ?? "",
    ref: process.env.GITHUB_REF_NAME ?? "main",
    runUrl: "",
    runId: process.env.GITHUB_RUN_ID ?? "",
    date: new Date().toISOString().slice(0, 10),
    statuses: {},
    outJson: "",
    outPerf: "",
    outSummary: "",
    outWeekly: "",
  };
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (arg === "--results-dir") opts.resultsDir = path.resolve(argv[++i]);
    else if (arg === "--budgets") opts.budgetsPath = path.resolve(argv[++i]);
    else if (arg === "--previous") opts.previousPath = path.resolve(argv[++i]);
    else if (arg === "--tier") opts.tier = argv[++i];
    else if (arg === "--sha") opts.sha = argv[++i];
    else if (arg === "--ref") opts.ref = argv[++i];
    else if (arg === "--run-url") opts.runUrl = argv[++i];
    else if (arg === "--run-id") opts.runId = argv[++i];
    else if (arg === "--date") opts.date = argv[++i];
    else if (arg === "--status") {
      const [k, v] = argv[++i].split("=");
      opts.statuses[k] = v;
    } else if (arg === "--out-json") opts.outJson = path.resolve(argv[++i]);
    else if (arg === "--out-perf") opts.outPerf = path.resolve(argv[++i]);
    else if (arg === "--out-summary") opts.outSummary = path.resolve(argv[++i]);
    else if (arg === "--out-weekly") opts.outWeekly = path.resolve(argv[++i]);
    else throw new Error(`unknown argument: ${arg}`);
  }
  return opts;
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const opts = parseArgs(process.argv.slice(2));
  const budgets = JSON.parse(readFileSync(opts.budgetsPath, "utf8"));
  const prevRows = readJsonIfExists(opts.previousPath, []);
  const previousValues = Object.fromEntries((Array.isArray(prevRows) ? prevRows : []).map((r) => [r.metric, r.value]));
  const suites = loadSuitesFromDir(opts.resultsDir, opts.statuses);
  const triage = triageSuites({
    suites,
    budgets,
    previousValues,
    meta: { tier: opts.tier, sha: opts.sha, ref: opts.ref, runUrl: opts.runUrl, runId: opts.runId, date: opts.date },
  });
  const vmCompPath = path.join(opts.resultsDir, "perf-vm-comparison.md");
  const vmComparisonMd = existsSync(vmCompPath) ? readFileSync(vmCompPath, "utf8") : "";
  const summaryMd = renderStepSummary(triage, { vmComparisonMd });
  const weeklyMd = renderWeeklyDigest(triage, { vmComparisonMd });

  for (const [outPath, content] of [
    [opts.outJson, `${JSON.stringify(triage, null, 2)}\n`],
    [opts.outPerf, `${JSON.stringify(triage.mergedRows, null, 2)}\n`],
    [opts.outSummary, summaryMd],
    [opts.outWeekly, weeklyMd],
  ]) {
    if (!outPath) continue;
    mkdirSync(path.dirname(outPath), { recursive: true });
    writeFileSync(outPath, content);
  }
  process.stdout.write(summaryMd);
}
