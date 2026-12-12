#!/usr/bin/env node
// Orchestrates the Conduit independent-release migration and rollback suite (#1632):
//   1. Builds or reuses immutable release artifacts (`v1`, `v2-breaking`, `v2-bridge`,
//      `v2-client`, `v2.1-bridge`) and verifies SHA-256 digests via `verify-manifest.mjs`.
//   2. Runs `tools/http-compat` static checks across all release transitions (`migration-evidence.mjs`).
//   3. Starts one isolated Docker `postgres:17-alpine` container (torn down in `finally`)
//      and drives real Chromium (`migration.spec.mjs`) over the same-origin reverse proxy
//      (`proxy.mjs`) and immutable Go servers for all 4 scenarios.
//   4. Emits a redacted, sanitized `evidence.json` bundle combining #1630 compat reports,
//      #1631 manifest/matrix results (when present), and #1632 migration/rollback traces,
//      enforcing zero secret leaks via `assertNoSecretLeak`.
import { spawnSync } from "node:child_process";
import { randomBytes } from "node:crypto";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import process from "node:process";
import { fileURLToPath } from "node:url";

import { buildArtifacts } from "./build-artifacts.mjs";
import {
  assertNoSecretLeak,
  CLIENT_NODE_MODULES,
  COMPAT_DIR,
  DEFAULT_ARTIFACTS_DIR,
  resolveFlickBin,
  resolveStdPath,
} from "./common.mjs";
import {
  buildEvidenceBundle,
  REQUIRED_RELEASES,
  runStaticContractSuite,
  summarizeMatrixReportIfPresent,
} from "./migration-evidence.mjs";
import { createPairDatabase, startIsolatedPostgres, stopIsolatedPostgres } from "./runtime-env.mjs";

const VERIFY_SCRIPT = join(COMPAT_DIR, "verify-manifest.mjs");
const PLAYWRIGHT_CONFIG = join(COMPAT_DIR, "playwright.config.mjs");
const PLAYWRIGHT_BIN = join(CLIENT_NODE_MODULES, ".bin/playwright");

function verifyAllArtifacts(artifactsDir) {
  const res = spawnSync(
    process.execPath,
    [VERIFY_SCRIPT, "--artifacts-dir", artifactsDir, "--releases", REQUIRED_RELEASES.join(",")],
    { encoding: "utf8", maxBuffer: 8 << 20 },
  );
  if (res.error) throw new Error(`verify-manifest.mjs spawn failed: ${res.error.message}`);
  if (res.status !== 0) {
    throw new Error(`Manifest verification failed:\n${res.stderr || res.stdout}`);
  }
  return res.stdout.trim();
}

function runMigrationPlaywright({ configPayload, telemetryOut, pwOutputDir, jwtSecret }) {
  const env = {
    ...process.env,
    COMPAT_MIGRATION_CONFIG_JSON: JSON.stringify(configPayload),
    COMPAT_TELEMETRY_OUT: telemetryOut,
    COMPAT_PW_OUTPUT_DIR: pwOutputDir,
    COMPAT_PW_TEST_MATCH: "migration.spec.mjs",
    COMPAT_PW_TIMEOUT_MS: "120000",
    COMPAT_JWT_SECRET: jwtSecret,
    NO_COLOR: "1",
  };
  delete env.FORCE_COLOR;

  const res = spawnSync(PLAYWRIGHT_BIN, ["test", "--config", PLAYWRIGHT_CONFIG], {
    cwd: COMPAT_DIR,
    env,
    encoding: "utf8",
    maxBuffer: 16 << 20,
  });
  if (res.error) throw new Error(`Playwright spawn failed for migration suite: ${res.error.message}`);
  return res;
}

function parseArgs(argv) {
  const opts = {
    outDir: DEFAULT_ARTIFACTS_DIR,
    evidenceOut: null,
    flickBin: null,
    skipBuild: false,
  };
  for (let i = 0; i < argv.length; i++) {
    const flag = argv[i];
    const next = () => {
      if (i + 1 >= argv.length) throw new Error(`Missing value for ${flag}`);
      return argv[++i];
    };
    switch (flag) {
      case "--out-dir":
        opts.outDir = next();
        break;
      case "--evidence-out":
        opts.evidenceOut = next();
        break;
      case "--flick":
        opts.flickBin = next();
        break;
      case "--skip-build":
        opts.skipBuild = true;
        break;
      default:
        throw new Error(`Unknown option: ${flag}`);
    }
  }
  return opts;
}

export async function runMigration({
  outDir = DEFAULT_ARTIFACTS_DIR,
  evidenceOut = null,
  flickBin = resolveFlickBin(),
  stdPath = resolveStdPath(),
  skipBuild = false,
} = {}) {
  const resolvedOutDir = resolve(outDir);
  const resolvedEvidencePath = resolve(evidenceOut ?? join(resolvedOutDir, "evidence.json"));
  const resolvedFlick = resolveFlickBin(flickBin);
  const resolvedStd = resolve(stdPath);

  let manifest;
  if (skipBuild) {
    manifest = JSON.parse(readFileSync(join(resolvedOutDir, "manifest.json"), "utf8"));
  } else {
    ({ manifest } = buildArtifacts({
      outDir: resolvedOutDir,
      flickBin: resolvedFlick,
      stdPath: resolvedStd,
      releaseIds: [...REQUIRED_RELEASES],
    }));
  }

  console.log("[run-migration] Verifying immutable release artifacts against manifest.json...");
  console.log(verifyAllArtifacts(resolvedOutDir));

  const compatDir = join(resolvedOutDir, "http-compat");
  const telemetryOut = join(resolvedOutDir, "telemetry", "migration-rollback.json");
  const pwOutputDir = join(resolvedOutDir, "pw-results", "migration");
  mkdirSync(compatDir, { recursive: true });
  mkdirSync(dirname(telemetryOut), { recursive: true });

  console.log("[run-migration] Running bidirectional tools/http-compat contract checks...");
  const contractChecks = runStaticContractSuite({
    outDir: resolvedOutDir,
    manifest,
    compatDir,
    flickBin: resolvedFlick,
    stdPath: resolvedStd,
  });

  const jwtSecret = `conduit-migration-key-${randomBytes(16).toString("hex")}`;
  const pg = await startIsolatedPostgres();
  let cleanedUp = false;

  const cleanup = () => {
    if (cleanedUp) return;
    cleanedUp = true;
    stopIsolatedPostgres(pg.containerId);
  };

  const onSignal = (sig) => {
    cleanup();
    process.exit(sig === "SIGINT" ? 130 : 143);
  };
  process.once("SIGINT", onSignal);
  process.once("SIGTERM", onSignal);

  try {
    console.log(`[run-migration] PostgreSQL ready in ${pg.name} (${pg.host}:${pg.port})`);
    const dbName = "conduit_migration_live";
    createPairDatabase(pg.containerId, dbName);
    const databaseUrl = `postgres://postgres:conduit@${pg.host}:${pg.port}/${dbName}`;

    const pwRes = runMigrationPlaywright({
      configPayload: {
        artifactsDir: resolvedOutDir,
        manifestPath: join(resolvedOutDir, "manifest.json"),
        databaseUrl,
      },
      telemetryOut,
      pwOutputDir,
      jwtSecret,
    });

    process.stdout.write(pwRes.stdout || "");
    if (pwRes.stderr) process.stderr.write(pwRes.stderr);
    if (pwRes.status !== 0) {
      throw new Error(`Playwright migration/rollback suite FAILED (exit ${pwRes.status})`);
    }

    const migrationTelemetry = JSON.parse(readFileSync(telemetryOut, "utf8"));
    for (const key of [
      "blockedDirectRollout",
      "expandPhaseUpgrade",
      "v2ClientAndDeclaredRollback",
      "blockedRollbackPastFloor",
    ]) {
      if (!migrationTelemetry.scenarios?.[key]?.passed) {
        throw new Error(`Migration telemetry missing passing scenario "${key}"`);
      }
    }

    const matrixSummary = summarizeMatrixReportIfPresent(resolvedOutDir);
    const evidence = buildEvidenceBundle({
      outDir: resolvedOutDir,
      manifest,
      contractChecks,
      matrixSummary,
      migrationTelemetry,
    });

    const serialized = `${JSON.stringify(evidence, null, 2)}\n`;
    assertNoSecretLeak(serialized, [jwtSecret]);
    mkdirSync(dirname(resolvedEvidencePath), { recursive: true });
    writeFileSync(resolvedEvidencePath, serialized);

    console.log("\n[run-migration] Release-evidence summary:");
    console.log("  1. Blocked direct rollout (v1 <-> v2-breaking + dual-write): VERIFIED BLOCKED");
    console.log(
      `  2. Expand-phase upgrade (v1 -> v2-bridge, open Tab A docLoads=${migrationTelemetry.scenarios.expandPhaseUpgrade.tabA.loadCount}, reloaded=${migrationTelemetry.scenarios.expandPhaseUpgrade.tabA.reloaded}): PASSED`,
    );
    console.log(
      "  3. v2-client Tab B + declared rollback (v2.1-bridge -> v2-bridge, Tab A + Tab B both live): PASSED",
    );
    console.log(
      `  4. Blocked rollback past floor (v2-client -> server-v1, HTTP ${migrationTelemetry.scenarios.blockedRollbackPastFloor.tabBV2Client.status} on /api/v2/tags): VERIFIED BLOCKED`,
    );
    console.log(`[run-migration] Wrote redacted evidence bundle to ${resolvedEvidencePath}`);
    return evidence;
  } finally {
    process.removeListener("SIGINT", onSignal);
    process.removeListener("SIGTERM", onSignal);
    cleanup();
  }
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  try {
    const opts = parseArgs(process.argv.slice(2));
    await runMigration(opts);
  } catch (error) {
    console.error(error instanceof Error ? error.message : String(error));
    process.exit(1);
  }
}
