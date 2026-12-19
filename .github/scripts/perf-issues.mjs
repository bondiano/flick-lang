// Synchronize GitHub issues from target/perf-triage.json:
// - `--publish-weekly`: create or update the rolling weekly digest issue
//   (`<!-- flick-perf-report:weekly -->`) with label `area:performance` and
//   append a deduplicated weekly snapshot comment.
// - `--sync-regressions`: for every non-skipped area, create or update a
//   deduplicated regression issue (`<!-- flick-perf-regression:<area> -->`)
//   with labels `area:performance`, `bug` on severe degradation, and post a
//   one-time recovery comment when a previously degraded area returns to clean.
// - `--dry-run`: compute and print actions without mutating GitHub.
//
//   node .github/scripts/perf-issues.mjs --triage target/perf-triage.json \
//     --weekly-md target/perf-weekly.md [--publish-weekly] [--sync-regressions] [--dry-run]
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

import {
  ALL_AREAS,
  renderRegressionIssue,
  renderWeeklySnapshotComment,
} from "../../tools/perf/triage.mjs";

const WEEKLY_MARKER = "<!-- flick-perf-report:weekly -->";
const WEEKLY_TITLE = "Performance digest (weekly)";

/** Default GitHub client backed by `gh api` (requires `GH_TOKEN` and `issues: write`). */
export function createGhClient({ repo, env = process.env } = {}) {
  if (!repo) throw new Error("missing GITHUB_REPOSITORY");
  const api = (endpoint, { method = "GET", body = null } = {}) => {
    const args = ["api", "--method", method, endpoint];
    let input;
    if (body !== null) {
      args.push("--input", "-");
      input = JSON.stringify(body);
    }
    const out = execFileSync("gh", args, { encoding: "utf8", env, input });
    return out.trim() ? JSON.parse(out) : null;
  };
  return {
    listOpenPerfIssues() {
      const items = api(`repos/${repo}/issues?state=open&labels=area:performance&per_page=100`);
      return (Array.isArray(items) ? items : []).filter((i) => !i.pull_request);
    },
    listComments(issueNumber) {
      const items = api(`repos/${repo}/issues/${issueNumber}/comments?per_page=100`);
      return Array.isArray(items) ? items : [];
    },
    createIssue({ title, body, labels }) {
      return api(`repos/${repo}/issues`, { method: "POST", body: { title, body, labels } });
    },
    updateIssue(issueNumber, { title, body }) {
      return api(`repos/${repo}/issues/${issueNumber}`, { method: "PATCH", body: { title, body } });
    },
    createComment(issueNumber, body) {
      return api(`repos/${repo}/issues/${issueNumber}/comments`, { method: "POST", body: { body } });
    },
  };
}

function extractMarkerValue(body, prefix) {
  if (!body) return null;
  const escaped = prefix.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  const match = body.match(new RegExp(`<!-- ${escaped}([^>]+?) -->`));
  return match ? match[1].trim() : null;
}

/**
 * Pure orchestration against an injectable GitHub client. Returns the list of
 * performed (or planned, under `dryRun`) actions for logging and testing.
 */
export function syncPerfIssues({
  triage,
  weeklyBody = "",
  publishWeekly = false,
  syncRegressions = false,
  dryRun = false,
  client,
}) {
  const actions = [];
  if (!publishWeekly && !syncRegressions) return actions;

  const openIssues = client.listOpenPerfIssues();

  if (publishWeekly) {
    const existing = openIssues.find((issue) => (issue.body ?? "").includes(WEEKLY_MARKER));
    const snapshot = renderWeeklySnapshotComment(triage);
    const runMarker = `<!-- flick-perf-weekly-run:${triage.meta.runId || triage.meta.date} -->`;

    if (!existing) {
      actions.push({ type: "create_weekly_digest", title: WEEKLY_TITLE });
      if (!dryRun) {
        client.createIssue({
          title: WEEKLY_TITLE,
          body: weeklyBody,
          labels: ["area:performance"],
        });
      }
    } else {
      actions.push({ type: "update_weekly_digest", number: existing.number, title: WEEKLY_TITLE });
      if (!dryRun) {
        client.updateIssue(existing.number, { title: WEEKLY_TITLE, body: weeklyBody });
      }
      const comments = client.listComments(existing.number);
      const alreadyCommented = comments.some((c) => (c.body ?? "").includes(runMarker));
      if (!alreadyCommented) {
        actions.push({ type: "comment_weekly_digest", number: existing.number });
        if (!dryRun) {
          client.createComment(existing.number, snapshot);
        }
      }
    }
  }

  if (syncRegressions) {
    for (const area of ALL_AREAS) {
      const areaResult = triage.areas[area];
      if (!areaResult || areaResult.status === "skipped") continue;

      const marker = `<!-- flick-perf-regression:${area} -->`;
      const existing = openIssues.find((issue) => (issue.body ?? "").includes(marker));

      if (areaResult.hasSevere) {
        const rendered = renderRegressionIssue(area, areaResult, triage.meta);
        if (!existing) {
          actions.push({ type: "create_regression", area, title: rendered.title });
          if (!dryRun) {
            client.createIssue({
              title: rendered.title,
              body: rendered.body,
              labels: ["area:performance", "bug"],
            });
          }
        } else {
          const prevFp = extractMarkerValue(existing.body, "flick-perf-fingerprint:");
          const prevSha = extractMarkerValue(existing.body, "flick-perf-sha:");
          const curSha = triage.meta.sha || "unknown";

          actions.push({ type: "update_regression", area, number: existing.number, title: rendered.title });
          if (!dryRun) {
            client.updateIssue(existing.number, { title: rendered.title, body: rendered.body });
          }

          if (prevFp !== rendered.fingerprint || prevSha !== curSha) {
            const comment = [
              `<!-- flick-perf-update:${curSha}:${rendered.fingerprint} -->`,
              `Still severely degraded on \`${curSha.slice(0, 12)}\` (${triage.meta.date})${triage.meta.runUrl ? ` — [run](${triage.meta.runUrl})` : ""}.`,
              "",
              ...areaResult.severe.map(
                (m) => `- \`${m.metric}\`: **${m.value} ${m.unit}** (budget ${m.budget} ${m.unit}, severe limit ${m.severeLimit} ${m.unit})`,
              ),
              ...areaResult.suiteErrors.map((e) => `- Suite error: ${e}`),
            ].join("\n") + "\n";

            actions.push({ type: "comment_regression", area, number: existing.number });
            if (!dryRun) {
              client.createComment(existing.number, comment);
            }
          }
        }
      } else if (existing && areaResult.status === "success") {
        // Area recovered: post a one-time recovery note so a maintainer can close it.
        const recoveryMarker = `<!-- flick-perf-recovered:${area} -->`;
        const comments = client.listComments(existing.number);
        const lastComment = comments[comments.length - 1];
        const alreadyRecovered = (lastComment?.body ?? "").includes(recoveryMarker);
        if (!alreadyRecovered) {
          const shaShort = (triage.meta.sha || "unknown").slice(0, 12);
          const comment = [
            recoveryMarker,
            `Recovered on \`${shaShort}\` (${triage.meta.date})${triage.meta.runUrl ? ` in [workflow run](${triage.meta.runUrl})` : ""}: all \`${area}\` metrics are back within severe thresholds. Safe to close once verified.`,
          ].join("\n") + "\n";
          actions.push({ type: "comment_recovery", area, number: existing.number });
          if (!dryRun) {
            client.createComment(existing.number, comment);
          }
        }
      }
    }
  }

  return actions;
}

function parseArgs(argv) {
  const opts = {
    triagePath: "",
    weeklyMdPath: "",
    publishWeekly: false,
    syncRegressions: false,
    dryRun: false,
    repo: process.env.GITHUB_REPOSITORY ?? "",
  };
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (arg === "--triage") opts.triagePath = path.resolve(argv[++i]);
    else if (arg === "--weekly-md") opts.weeklyMdPath = path.resolve(argv[++i]);
    else if (arg === "--publish-weekly") opts.publishWeekly = true;
    else if (arg === "--sync-regressions") opts.syncRegressions = true;
    else if (arg === "--dry-run") opts.dryRun = true;
    else if (arg === "--repo") opts.repo = argv[++i];
    else throw new Error(`unknown argument: ${arg}`);
  }
  return opts;
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const opts = parseArgs(process.argv.slice(2));
  if (!opts.triagePath) throw new Error("--triage <path> is required");
  const triage = JSON.parse(readFileSync(opts.triagePath, "utf8"));
  const weeklyBody = opts.weeklyMdPath ? readFileSync(opts.weeklyMdPath, "utf8") : "";
  const client = createGhClient({ repo: opts.repo });
  const actions = syncPerfIssues({
    triage,
    weeklyBody,
    publishWeekly: opts.publishWeekly,
    syncRegressions: opts.syncRegressions,
    dryRun: opts.dryRun,
    client,
  });
  console.log(`${opts.dryRun ? "[dry-run] " : ""}perf-issues actions: ${JSON.stringify(actions)}`);
}
