// Markdown report renderers for GitHub Step Summaries, weekly performance
// digest issues, and deduplicated severe-degradation issues.
import { SUITES } from "./metrics.mjs";

export const REPRO_COMMANDS = {
  compiler: "just perf-suite compiler",
  vm: "just perf-suite vm",
  load: "just perf-suite load",
  "flick-bench": "just perf-suite flick-bench",
  "scaling-and-size": "just perf-scaling && just bundle-size",
  bench: "just bench",
};

export const EXTRA_AREAS = ["scaling-and-size", "bench"];
export const ALL_AREAS = [...Object.keys(SUITES), ...EXTRA_AREAS];

export function formatNum(n) {
  if (n === null || n === undefined || !Number.isFinite(n)) return "—";
  if (Number.isInteger(n)) return String(n);
  return String(Math.round(n * 100) / 100);
}

function formatDelta(pct, better) {
  if (pct === null || pct === undefined || !Number.isFinite(pct)) return "—";
  const sign = pct > 0 ? "+" : "";
  const bad = better === "lower" ? pct > 5 : pct < -5;
  const good = better === "lower" ? pct < -5 : pct > 5;
  const tag = bad ? " ▲" : good ? " ▼" : "";
  return `${sign}${pct}%${tag}`;
}

const SEVERITY_BADGE = {
  severe: "🔴 severe",
  warning: "🟡 warn",
  ok: "🟢 ok",
  improved: "✨ slack",
  info: "ℹ️ info",
};

function renderMetricTable(metrics) {
  const lines = [
    "| metric | value | unit | budget | vs prev | status |",
    "|---|---:|---|---:|---:|---|",
  ];
  for (const m of metrics) {
    const budgetCol =
      m.budget === null
        ? "—"
        : `${formatNum(m.budget)}${m.tolerance ? ` ±${Math.round(m.tolerance * 100)}%` : ""}${m.runner ? ` (${m.runner})` : ""}`;
    lines.push(
      `| \`${m.metric}\` | ${formatNum(m.value)} | ${m.unit} | ${budgetCol} | ${formatDelta(m.prevDeltaPct, m.better)} | ${SEVERITY_BADGE[m.severity] ?? m.severity} |`,
    );
  }
  return lines.join("\n");
}

/** Render concise GitHub Step Summary for any perf run (fast or full). */
export function renderStepSummary(triage, { vmComparisonMd = "" } = {}) {
  const { meta, areas, counts } = triage;
  const lines = [
    `## Performance Report (${meta.tier})`,
    "",
    `- **Date**: ${meta.date} · **Commit**: \`${(meta.sha || "local").slice(0, 12)}\` · **Tier**: \`${meta.tier}\``,
    `- **Summary**: ${counts.measured} metrics measured · ${counts.severe} severe · ${counts.warnings} warnings · ${counts.slack} tightenable`,
    "",
    "| suite | status | cpu | severe | warnings |",
    "|---|---|---|---:|---:|",
  ];
  for (const area of ALL_AREAS) {
    const a = areas[area];
    const icon =
      a.status === "skipped"
        ? "⏭️ skipped"
        : a.hasSevere
          ? "🔴 severe"
          : a.warnings.length > 0
            ? "🟡 warn"
            : "🟢 ok";
    lines.push(
      `| \`${area}\` | ${icon} | ${a.cpu || "—"} | ${a.severe.length + a.suiteErrors.length} | ${a.warnings.length} |`,
    );
  }

  for (const area of ALL_AREAS) {
    const a = areas[area];
    if (a.status === "skipped") continue;
    lines.push("", `### \`${area}\``);
    if (a.suiteErrors.length > 0) {
      lines.push("", "**Suite errors:**", ...a.suiteErrors.map((e) => `- ${e}`));
    }
    if (a.metrics.length > 0) lines.push("", renderMetricTable(a.metrics));
    if (a.summaryMarkdown) lines.push("", a.summaryMarkdown.trim());
  }

  if (vmComparisonMd.trim()) {
    lines.push("", "### VM Workload Comparison (reference)", "", vmComparisonMd.trim());
  }

  if (triage.slackMetrics.length > 0) {
    lines.push(
      "",
      "### Tightenable Budgets (well within budget)",
      "",
      ...triage.slackMetrics.slice(0, 12).map((m) => `- \`${m.metric}\`: ${m.reason}`),
    );
  }

  return `${lines.join("\n")}\n`;
}

/** Render the weekly rolling digest issue body (`<!-- flick-perf-report:weekly -->`). */
export function renderWeeklyDigest(triage, { vmComparisonMd = "" } = {}) {
  const { meta, counts, severeAreas } = triage;
  const header = [
    "<!-- flick-perf-report:weekly -->",
    `# Weekly Performance Digest (${meta.date})`,
    "",
    `Latest full run on \`${meta.ref || "main"}\` at commit \`${(meta.sha || "unknown").slice(0, 12)}\`${meta.runUrl ? ` ([workflow run](${meta.runUrl}))` : ""}.`,
    "",
    `- **Measured metrics**: ${counts.measured}`,
    `- **Severe degradations**: ${counts.severe}${severeAreas.length ? ` (${severeAreas.map((a) => `\`${a}\``).join(", ")})` : ""}`,
    `- **Mild budget warnings**: ${counts.warnings}`,
    `- **Budgets with slack (tightenable)**: ${counts.slack}`,
    "",
    renderStepSummary(triage, { vmComparisonMd }),
  ];
  return `${header.join("\n").trim()}\n`;
}

/** Render a compact weekly comment appended to the rolling digest issue. */
export function renderWeeklySnapshotComment(triage) {
  const { meta, counts, severeMetrics, warningMetrics } = triage;
  const lines = [
    `<!-- flick-perf-weekly-run:${meta.runId || meta.date} -->`,
    `### Weekly snapshot — ${meta.date} (\`${(meta.sha || "unknown").slice(0, 12)}\`)`,
    "",
    meta.runUrl ? `Run: ${meta.runUrl}` : "",
    `- Measured: **${counts.measured}** · Severe: **${counts.severe}** · Warnings: **${counts.warnings}** · Slack: **${counts.slack}**`,
  ].filter(Boolean);

  if (severeMetrics.length > 0) {
    lines.push(
      "",
      "**Severe degradations:**",
      ...severeMetrics.map(
        (m) => `- \`${m.metric}\` (${m.area}): **${formatNum(m.value)} ${m.unit}** (budget ${formatNum(m.budget)} ${m.unit}, severe limit ${formatNum(m.severeLimit)} ${m.unit})`,
      ),
    );
  }
  if (warningMetrics.length > 0) {
    lines.push(
      "",
      "**Mild warnings:**",
      ...warningMetrics.slice(0, 10).map(
        (m) => `- \`${m.metric}\` (${m.area}): ${formatNum(m.value)} ${m.unit} (budget ${formatNum(m.budget)} ${m.unit})`,
      ),
    );
  }
  return `${lines.join("\n")}\n`;
}

/** Stable fingerprint of the degraded metrics/errors for comment deduplication. */
export function regressionFingerprint(areaResult) {
  const keys = [
    ...areaResult.severe.map((m) => `m:${m.metric}`),
    ...areaResult.suiteErrors.map((e) => `e:${e.slice(0, 80)}`),
  ].sort();
  return keys.join("|");
}

/** Render an actionable GitHub issue title + body for a severely degraded area. */
export function renderRegressionIssue(area, areaResult, meta) {
  const topNames = areaResult.severe.slice(0, 3).map((m) => m.metric);
  const titleSuffix =
    topNames.length > 0
      ? `${topNames.join(", ")}${areaResult.severe.length > 3 ? ` (+${areaResult.severe.length - 3} more)` : ""}`
      : "suite failure";
  const title = `Perf regression (${area}): ${titleSuffix}`;
  const fp = regressionFingerprint(areaResult);
  const lines = [
    `<!-- flick-perf-regression:${area} -->`,
    `<!-- flick-perf-fingerprint:${fp} -->`,
    `<!-- flick-perf-sha:${meta.sha || "unknown"} -->`,
    `Severe performance degradation detected in scheduled \`perf\` suite \`${area}\`.`,
    "",
    `- **Date**: ${meta.date}`,
    `- **Commit**: \`${(meta.sha || "unknown").slice(0, 12)}\` (\`${meta.ref || "main"}\`)`,
    `- **Runner CPU**: ${areaResult.cpu || "unknown"}`,
    ...(meta.runUrl ? [`- **Workflow run**: ${meta.runUrl}`] : []),
    `- **Reproduce locally**: \`${REPRO_COMMANDS[area] ?? "just perf"}\``,
    "",
  ];

  if (areaResult.severe.length > 0) {
    lines.push(
      "### Severely degraded metrics",
      "",
      "| metric | measured | budget | severe threshold | vs prev |",
      "|---|---:|---:|---:|---:|",
    );
    for (const m of areaResult.severe) {
      lines.push(
        `| \`${m.metric}\` | **${formatNum(m.value)} ${m.unit}** | ${formatNum(m.budget)} ${m.unit}${m.tolerance ? ` ±${Math.round(m.tolerance * 100)}%` : ""} | ${formatNum(m.severeLimit)} ${m.unit} | ${formatDelta(m.prevDeltaPct, m.better)} |`,
      );
    }
    lines.push("");
  }

  if (areaResult.warnings.length > 0) {
    lines.push(
      "### Mild budget warnings in the same suite",
      "",
      ...areaResult.warnings.map(
        (m) => `- \`${m.metric}\`: ${formatNum(m.value)} ${m.unit} (budget ${formatNum(m.budget)} ${m.unit})`,
      ),
      "",
    );
  }

  if (areaResult.suiteErrors.length > 0) {
    lines.push("### Suite failures", "", ...areaResult.suiteErrors.map((e) => `- ${e}`), "");
  }

  if (areaResult.summaryMarkdown) {
    lines.push("### Suite output", "", areaResult.summaryMarkdown.trim(), "");
  }

  return { title, body: `${lines.join("\n").trim()}\n`, fingerprint: fp };
}
