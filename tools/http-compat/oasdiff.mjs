// Pinned oasdiff 1.38.0 wrapper executing OpenAPI 3.1 changelogs in both
// deployment directions (`old_client -> new_server` and `new_client -> old_server`).
import { spawnSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const TOOL_DIR = dirname(fileURLToPath(import.meta.url));
export const CONFIG_PATH = join(TOOL_DIR, "oasdiff-config.json");

export function loadOasdiffConfig() {
  return JSON.parse(readFileSync(CONFIG_PATH, "utf8"));
}

/** Query the installed `oasdiff` version string (e.g. `"1.38.0"`). */
export function getOasdiffVersion(oasdiffBin = process.env.OASDIFF_BIN ?? "oasdiff") {
  const res = spawnSync(oasdiffBin, ["--version"], { encoding: "utf8" });
  if (res.error) {
    throw new Error(`Failed to invoke oasdiff (${oasdiffBin}): ${res.error.message}`);
  }
  if (res.status !== 0) {
    throw new Error(`oasdiff --version exited ${res.status}: ${res.stderr || res.stdout}`);
  }
  const text = (res.stdout || res.stderr).trim();
  const match = /(\d+\.\d+\.\d+(?:-[^\s]+)?)/.exec(text);
  return {
    raw: text,
    version: match?.[1] ?? text,
  };
}

/**
 * Run `oasdiff changelog` comparing `baseSpecPath` (client contract) against
 * `revisionSpecPath` (server contract).
 */
export function runOasdiffChangelog(
  baseSpecPath,
  revisionSpecPath,
  { oasdiffBin = process.env.OASDIFF_BIN ?? "oasdiff", config = loadOasdiffConfig() } = {},
) {
  const args = [config.command, ...config.args, baseSpecPath, revisionSpecPath];
  const res = spawnSync(oasdiffBin, args, {
    encoding: "utf8",
    maxBuffer: 32 << 20,
  });
  if (res.error) {
    throw new Error(`Failed to invoke oasdiff (${oasdiffBin}): ${res.error.message}`);
  }
  if (res.status !== 0) {
    throw new Error(`oasdiff ${config.command} failed (exit ${res.status}):\n${res.stderr || res.stdout}`);
  }
  const raw = res.stdout.trim();
  const changes = raw.length === 0 ? [] : JSON.parse(raw);
  if (!Array.isArray(changes)) {
    throw new Error(`Expected JSON array from oasdiff changelog, got: ${typeof changes}`);
  }
  return changes;
}

/**
 * Run `oasdiff changelog` independently in both deployment directions:
 * - `old_client -> new_server`: client speaks `base`, server speaks `candidate`
 * - `new_client -> old_server`: client speaks `candidate`, server speaks `base`
 */
export function runBidirectionalOasdiff(
  baseSpecPath,
  candidateSpecPath,
  { oasdiffBin = process.env.OASDIFF_BIN ?? "oasdiff" } = {},
) {
  const config = loadOasdiffConfig();
  const versionInfo = getOasdiffVersion(oasdiffBin);
  const oldClientToNewServer = runOasdiffChangelog(baseSpecPath, candidateSpecPath, { oasdiffBin, config });
  const newClientToOldServer = runOasdiffChangelog(candidateSpecPath, baseSpecPath, { oasdiffBin, config });

  return {
    tool: {
      name: config.tool,
      expectedVersion: config.expectedVersion,
      version: versionInfo.version,
      versionMatchesPin: versionInfo.version === config.expectedVersion,
      command: config.command,
      args: [...config.args],
      configPath: "tools/http-compat/oasdiff-config.json",
      limitations: [...config.limitations],
    },
    changelogs: {
      "old_client -> new_server": oldClientToNewServer,
      "new_client -> old_server": newClientToOldServer,
    },
  };
}
