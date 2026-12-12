#!/usr/bin/env node
// CLI entrypoint for bidirectional Flick HTTP contract compatibility checks.
//
// Usage:
//   node tools/http-compat/cli.mjs check \
//     --base <project-dir|openapi.json> \
//     --candidate <project-dir|openapi.json> \
//     [--api <Module.api>] \
//     [--base-api <Module.api>] \
//     [--candidate-api <Module.api>] \
//     [--out <report.json>] \
//     [--waiver <waiver.json>]
//
// Exit codes (fail-closed):
//   0 = compatible (or unknown with every unknown item covered by a valid non-expired waiver)
//   1 = breaking change detected in at least one deployment direction
//   2 = unknown (strict export refusal or bare `{}` schema without a valid waiver)
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import process from "node:process";
import { fileURLToPath } from "node:url";

import { buildCompatibilityReport } from "./analyze.mjs";
import { loadOrExportContract } from "./export.mjs";
import { getOasdiffVersion, loadOasdiffConfig, runBidirectionalOasdiff } from "./oasdiff.mjs";

export function parseArgs(argv) {
  const args = [...argv];
  const command = args.shift();
  if (command !== "check") {
    throw new Error(
      "Usage: cli.mjs check --base <dir|spec> --candidate <dir|spec> [--api <Module.api>] [--out <report.json>] [--waiver <waiver.json>]",
    );
  }
  const opts = {
    base: null,
    candidate: null,
    api: null,
    baseApi: null,
    candidateApi: null,
    out: null,
    waiver: null,
    flickBin: null,
    oasdiffBin: null,
    now: null,
  };
  for (let i = 0; i < args.length; i++) {
    const flag = args[i];
    const next = () => {
      if (i + 1 >= args.length) throw new Error(`Missing value for ${flag}`);
      return args[++i];
    };
    switch (flag) {
      case "--base":
        opts.base = next();
        break;
      case "--candidate":
        opts.candidate = next();
        break;
      case "--api":
        opts.api = next();
        break;
      case "--base-api":
        opts.baseApi = next();
        break;
      case "--candidate-api":
        opts.candidateApi = next();
        break;
      case "--out":
        opts.out = next();
        break;
      case "--waiver":
        opts.waiver = next();
        break;
      case "--flick":
        opts.flickBin = next();
        break;
      case "--oasdiff":
        opts.oasdiffBin = next();
        break;
      case "--now":
        opts.now = new Date(next());
        break;
      default:
        throw new Error(`Unknown option: ${flag}`);
    }
  }
  if (!opts.base || !opts.candidate) {
    throw new Error("Both --base and --candidate are required.");
  }
  return opts;
}

/** Execute a bidirectional contract check and return the structured report. */
export function checkContracts({
  base,
  candidate,
  api = null,
  baseApi = null,
  candidateApi = null,
  out = null,
  waiver = null,
  waiverDoc = null,
  flickBin = null,
  oasdiffBin = process.env.OASDIFF_BIN ?? "oasdiff",
  stdPath = undefined,
  now = new Date(),
}) {
  const workDir = mkdtempSync(join(tmpdir(), "flick-http-compat-"));
  try {
    const baseSpecOut = join(workDir, "base.openapi.json");
    const candidateSpecOut = join(workDir, "candidate.openapi.json");

    const baseResult = loadOrExportContract({
      input: base,
      api: baseApi ?? api,
      outFile: baseSpecOut,
      side: "base",
      flickBin,
      ...(stdPath ? { stdPath } : {}),
    });
    const candidateResult = loadOrExportContract({
      input: candidate,
      api: candidateApi ?? api,
      outFile: candidateSpecOut,
      side: "candidate",
      flickBin,
      ...(stdPath ? { stdPath } : {}),
    });

    const loadedWaiverDoc = waiverDoc ?? (waiver ? JSON.parse(readFileSync(resolve(waiver), "utf8")) : null);
    const unknowns = [...baseResult.unknowns, ...candidateResult.unknowns];

    let tool;
    let changelogs = null;
    if (baseResult.ok && candidateResult.ok) {
      const diff = runBidirectionalOasdiff(baseResult.specPath, candidateResult.specPath, { oasdiffBin });
      tool = diff.tool;
      changelogs = diff.changelogs;
    } else {
      const config = loadOasdiffConfig();
      const versionInfo = getOasdiffVersion(oasdiffBin);
      tool = {
        name: config.tool,
        expectedVersion: config.expectedVersion,
        version: versionInfo.version,
        versionMatchesPin: versionInfo.version === config.expectedVersion,
        command: config.command,
        args: [...config.args],
        configPath: "tools/http-compat/oasdiff-config.json",
        limitations: [...config.limitations],
      };
    }

    const report = buildCompatibilityReport({
      tool,
      artifacts: {
        base: baseResult.artifact,
        candidate: candidateResult.artifact,
      },
      baseSpec: baseResult.spec,
      candidateSpec: candidateResult.spec,
      changelogs,
      unknowns,
      waiverDoc: loadedWaiverDoc,
      now: now ?? new Date(),
    });

    if (out) {
      const outPath = resolve(out);
      mkdirSync(dirname(outPath), { recursive: true });
      writeFileSync(outPath, `${JSON.stringify(report, null, 2)}\n`);
    }

    return report;
  } finally {
    rmSync(workDir, { recursive: true, force: true });
  }
}

function formatSummary(report) {
  const lines = [
    `verdict: ${report.verdict}${report.waived ? " (waived)" : ""}`,
    `tool: ${report.tool.name} ${report.tool.version} (pinned ${report.tool.expectedVersion})`,
    `base: ${report.artifacts.base.artifactDigest ?? "export-refused"} (source ${report.artifacts.base.sourceDigest})`,
    `candidate: ${report.artifacts.candidate.artifactDigest ?? "export-refused"} (source ${report.artifacts.candidate.sourceDigest})`,
  ];
  for (const [dir, res] of Object.entries(report.directions)) {
    lines.push(
      `  ${dir}: ${res.verdict} (request=${res.summary.request}, success=${res.summary.success}, typed_error=${res.summary.typed_error})`,
    );
    for (const b of res.breaking) {
      lines.push(
        `    [breaking] ${b.kind} ${b.method ?? "?"} ${b.route ?? "?"}${b.status ? ` ${b.status}` : ""}${b.field ? ` field=${b.field}` : ""} (${b.rule}): ${b.reason}`,
      );
    }
  }
  for (const u of report.unknowns) {
    lines.push(
      `  [unknown] ${u.kind} path=${u.path ?? "?"}${u.sourceSpan ? ` at ${u.sourceSpan}` : ""}: ${u.reason}`,
    );
  }
  return lines.join("\n");
}

function main(argv = process.argv.slice(2)) {
  try {
    const opts = parseArgs(argv);
    const report = checkContracts({
      base: opts.base,
      candidate: opts.candidate,
      api: opts.api,
      baseApi: opts.baseApi,
      candidateApi: opts.candidateApi,
      out: opts.out,
      waiver: opts.waiver,
      flickBin: opts.flickBin,
      oasdiffBin: opts.oasdiffBin ?? undefined,
      now: opts.now ?? new Date(),
    });
    console.log(formatSummary(report));
    return report.exitCode;
  } catch (error) {
    console.error(error instanceof Error ? error.message : String(error));
    return 3;
  }
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  process.exit(main());
}
