#!/usr/bin/env node
// Orchestrates the Conduit browser/HTTP compatibility matrix (#1631):
//   1. Builds isolated immutable releases (`build-artifacts.mjs`) and deletes staging sources.
//   2. Starts one isolated Docker `postgres:17-alpine` container (torn down in `finally`).
//   3. For each of the 4 breaking-matrix pairs + compatible control `(v1, v2-bridge)`:
//      - Verifies immutable artifact digests via `verify-manifest.mjs`.
//      - Cross-checks OpenAPI contracts with `tools/http-compat/cli.mjs`.
//      - Launches the immutable Go server binary on an ephemeral port with `STATIC_DIR=<client>/client/dist`
//        and an isolated PostgreSQL database.
//      - Drives real Chromium via `@playwright/test` (`matrix.spec.mjs`) across all 3 boundaries.
//   4. Writes a redacted `matrix-report.json` with secret-leak assertions.
import { spawnSync } from "node:child_process";
import { randomBytes } from "node:crypto";
import { mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import process from "node:process";
import { fileURLToPath } from "node:url";

import { buildArtifacts } from "./build-artifacts.mjs";
import {
  assertNoSecretLeak,
  CLIENT_NODE_MODULES,
  COMPAT_DIR,
  DEFAULT_ARTIFACTS_DIR,
  HTTP_COMPAT_CLI,
  MATRIX_PAIRS,
  REPO_ROOT,
  resolveFlickBin,
  resolveStdPath,
} from "./common.mjs";
import {
  allocateEphemeralPort,
  createPairDatabase,
  startIsolatedPostgres,
  startServer,
  stopIsolatedPostgres,
  stopServer,
} from "./runtime-env.mjs";

const VERIFY_SCRIPT = join(COMPAT_DIR, "verify-manifest.mjs");
const PLAYWRIGHT_CONFIG = join(COMPAT_DIR, "playwright.config.mjs");
const PLAYWRIGHT_BIN = join(CLIENT_NODE_MODULES, ".bin/playwright");

function verifyPairArtifacts(artifactsDir, clientId, serverId) {
  const uniqueIds = [...new Set([clientId, serverId])];
  const res = spawnSync(
    process.execPath,
    [VERIFY_SCRIPT, "--artifacts-dir", artifactsDir, "--releases", uniqueIds.join(",")],
    { encoding: "utf8", maxBuffer: 8 << 20 },
  );
  if (res.error) throw new Error(`verify-manifest.mjs spawn failed: ${res.error.message}`);
  if (res.status !== 0) {
    throw new Error(`Manifest verification failed before (${clientId}, ${serverId}):\n${res.stderr || res.stdout}`);
  }
  return res.stdout.trim();
}

function runHttpCompatCheck({ baseSpecPath, candidateSpecPath, outPath, flickBin, stdPath }) {
  const env = { ...process.env, FLICK_BIN: flickBin, FLICK_STD_PATH: stdPath, NO_COLOR: "1" };
  delete env.FORCE_COLOR;
  const res = spawnSync(
    process.execPath,
    [HTTP_COMPAT_CLI, "check", "--base", baseSpecPath, "--candidate", candidateSpecPath, "--out", outPath],
    {
      cwd: REPO_ROOT,
      env,
      encoding: "utf8",
      maxBuffer: 16 << 20,
    },
  );
  if (res.error) throw new Error(`http-compat CLI spawn failed: ${res.error.message}`);
  if (res.status !== 0 && res.status !== 1) {
    throw new Error(`http-compat CLI failed unexpectedly (exit ${res.status}):\n${res.stderr || res.stdout}`);
  }
  const report = JSON.parse(readFileSync(outPath, "utf8"));
  return { exitCode: res.status, report };
}

function runPlaywrightForPair({ pairPayload, baseUrl, telemetryOut, pwOutputDir, jwtSecret }) {
  const env = {
    ...process.env,
    COMPAT_PAIR_JSON: JSON.stringify(pairPayload),
    COMPAT_BASE_URL: baseUrl,
    COMPAT_TELEMETRY_OUT: telemetryOut,
    COMPAT_PW_OUTPUT_DIR: pwOutputDir,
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
  if (res.error) throw new Error(`Playwright spawn failed for ${pairPayload.label}: ${res.error.message}`);
  return res;
}

function parseArgs(argv) {
  const opts = {
    outDir: DEFAULT_ARTIFACTS_DIR,
    reportPath: null,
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
      case "--report":
        opts.reportPath = next();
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

export async function runMatrix({
  outDir = DEFAULT_ARTIFACTS_DIR,
  reportPath = null,
  flickBin = resolveFlickBin(),
  stdPath = resolveStdPath(),
  skipBuild = false,
} = {}) {
  const resolvedOutDir = resolve(outDir);
  const resolvedReportPath = resolve(reportPath ?? join(resolvedOutDir, "matrix-report.json"));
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
    }));
  }

  const telemetryDir = join(resolvedOutDir, "telemetry");
  const compatReportsDir = join(resolvedOutDir, "http-compat");
  const pwOutputDir = join(resolvedOutDir, "pw-results");
  rmSync(telemetryDir, { recursive: true, force: true });
  rmSync(compatReportsDir, { recursive: true, force: true });
  rmSync(pwOutputDir, { recursive: true, force: true });
  mkdirSync(telemetryDir, { recursive: true });
  mkdirSync(compatReportsDir, { recursive: true });

  const jwtSecret = `conduit-compat-secret-${randomBytes(16).toString("hex")}`;
  const pg = await startIsolatedPostgres();
  let activeServer = null;
  let cleanedUp = false;

  const cleanup = async () => {
    if (cleanedUp) return;
    cleanedUp = true;
    if (activeServer) {
      await stopServer(activeServer);
      activeServer = null;
    }
    stopIsolatedPostgres(pg.containerId);
  };

  const onSignal = (sig) => {
    cleanup().finally(() => process.exit(sig === "SIGINT" ? 130 : 143));
  };
  process.once("SIGINT", onSignal);
  process.once("SIGTERM", onSignal);

  const pairResults = [];

  try {
    console.log(`[run-matrix] PostgreSQL ready in ${pg.name} (${pg.host}:${pg.port})`);

    for (let idx = 0; idx < MATRIX_PAIRS.length; idx++) {
      const pair = MATRIX_PAIRS[idx];
      const clientRelease = manifest.releases[pair.client];
      const serverRelease = manifest.releases[pair.server];
      if (!clientRelease || !serverRelease) {
        throw new Error(`Missing release in manifest for pair ${pair.label}`);
      }

      console.log(`\n[run-matrix] === Pair ${idx + 1}/${MATRIX_PAIRS.length}: ${pair.label} (${pair.kind}) ===`);

      // 1. Re-hash immutable artifacts against manifest.json before launching pair.
      const verifyMessage = verifyPairArtifacts(resolvedOutDir, pair.client, pair.server);
      console.log(verifyMessage);

      const clientOpenApiPath = join(resolvedOutDir, clientRelease.openapi.path);
      const serverOpenApiPath = join(resolvedOutDir, serverRelease.openapi.path);
      const serverBinPath = join(resolvedOutDir, serverRelease.serverBinary.path);
      const clientDistPath = join(resolvedOutDir, clientRelease.clientDir);

      // 2. Cross-check OpenAPI contracts via tools/http-compat/cli.mjs.
      const compatOutPath = join(compatReportsDir, `${pair.id}.json`);
      const staticCheck = runHttpCompatCheck({
        baseSpecPath: clientOpenApiPath,
        candidateSpecPath: serverOpenApiPath,
        outPath: compatOutPath,
        flickBin: resolvedFlick,
        stdPath: resolvedStd,
      });
      const directionReport = staticCheck.report.directions["old_client -> new_server"];
      if (directionReport.verdict !== pair.expectedDirectionVerdict) {
        throw new Error(
          `Static http-compat mismatch for ${pair.label}: expected ${pair.expectedDirectionVerdict}, got ${directionReport.verdict}`,
        );
      }

      // 3. Provision isolated Postgres DB + launch immutable Go server with immutable client STATIC_DIR.
      const dbName = `conduit_pair_${idx}_${pair.id.replace(/[^a-z0-9]/gi, "_")}`;
      createPairDatabase(pg.containerId, dbName);
      const port = await allocateEphemeralPort();
      const databaseUrl = `postgres://postgres:conduit@${pg.host}:${pg.port}/${dbName}`;

      const server = await startServer({
        binaryPath: serverBinPath,
        staticDir: clientDistPath,
        databaseUrl,
        jwtSecret,
        port,
      });
      activeServer = server.child;

      const telemetryOut = join(telemetryDir, `${pair.id}.json`);
      let pwResult;
      try {
        pwResult = runPlaywrightForPair({
          pairPayload: {
            ...pair,
            clientOpenApiPath,
            serverOpenApiPath,
          },
          baseUrl: server.baseUrl,
          telemetryOut,
          pwOutputDir: join(pwOutputDir, pair.id),
          jwtSecret,
        });
      } finally {
        await stopServer(server.child);
        activeServer = null;
      }

      process.stdout.write(pwResult.stdout || "");
      if (pwResult.stderr) process.stderr.write(pwResult.stderr);
      if (pwResult.status !== 0) {
        throw new Error(`Playwright matrix checks FAILED for ${pair.label} (exit ${pwResult.status})`);
      }

      const telemetry = JSON.parse(readFileSync(telemetryOut, "utf8"));
      const boundaryNames = new Set(telemetry.boundaries.map((b) => b.boundary));
      for (const required of [
        "get_tags",
        "request_body_register",
        "request_body_create_article",
        "typed_error_unauthorized_login",
        "typed_error_unprocessable_register",
      ]) {
        if (!boundaryNames.has(required)) {
          throw new Error(`Pair ${pair.label} missing required boundary telemetry "${required}"`);
        }
      }

      const tagsBoundary = telemetry.boundaries.find((b) => b.boundary === "get_tags");
      const runtimeMatchesStatic =
        (directionReport.verdict === "compatible" && tagsBoundary.decoderResult.ok === true) ||
        (directionReport.verdict === "breaking" && tagsBoundary.decoderResult.ok === false);
      if (!runtimeMatchesStatic) {
        throw new Error(
          `Runtime/static disagreement for ${pair.label}: static=${directionReport.verdict}, runtime tags decoder ok=${tagsBoundary.decoderResult.ok}`,
        );
      }

      pairResults.push({
        pair: {
          id: pair.id,
          label: pair.label,
          client: pair.client,
          server: pair.server,
          kind: pair.kind,
          expectTagsOk: pair.expectTagsOk,
        },
        artifacts: {
          manifestVerified: true,
          clientOpenApiSha256: clientRelease.openapi.sha256,
          serverOpenApiSha256: serverRelease.openapi.sha256,
          serverBinarySha256: serverRelease.serverBinary.sha256,
          clientAssetCount: clientRelease.clientAssets.length,
        },
        staticHttpCompat: {
          cliExitCode: staticCheck.exitCode,
          overallVerdict: staticCheck.report.verdict,
          direction: "old_client -> new_server",
          directionVerdict: directionReport.verdict,
          summary: directionReport.summary,
          breaking: directionReport.breaking,
        },
        runtimeMatchesStatic,
        pageErrors: telemetry.pageErrors,
        boundaries: telemetry.boundaries,
        exchanges: telemetry.exchanges,
      });
    }

    // Cross-check bridge rollback floor (`v2-bridge` <-> `v2.1-bridge`) when present.
    let bridgeRollbackCheck = null;
    if (manifest.releases["v2-bridge"] && manifest.releases["v2.1-bridge"]) {
      const outPath = join(compatReportsDir, "v2-bridge__v2.1-bridge.json");
      const check = runHttpCompatCheck({
        baseSpecPath: join(resolvedOutDir, manifest.releases["v2-bridge"].openapi.path),
        candidateSpecPath: join(resolvedOutDir, manifest.releases["v2.1-bridge"].openapi.path),
        outPath,
        flickBin: resolvedFlick,
        stdPath: resolvedStd,
      });
      if (check.exitCode !== 0 || check.report.verdict !== "compatible") {
        throw new Error(
          `Expected v2-bridge <-> v2.1-bridge to be compatible in both directions, got ${check.report.verdict}`,
        );
      }
      bridgeRollbackCheck = {
        base: "v2-bridge",
        candidate: "v2.1-bridge",
        verdict: check.report.verdict,
        directions: {
          "old_client -> new_server": check.report.directions["old_client -> new_server"].verdict,
          "new_client -> old_server": check.report.directions["new_client -> old_server"].verdict,
        },
      };
    }

    const report = {
      schemaVersion: 1,
      generatedAt: new Date().toISOString(),
      gitRevision: manifest.gitRevision,
      tools: manifest.tools,
      manifestPath: join(resolvedOutDir, "manifest.json"),
      pairs: pairResults,
      bridgeRollbackCheck,
      overallPassed: true,
    };

    const serialized = `${JSON.stringify(report, null, 2)}\n`;
    assertNoSecretLeak(serialized, [jwtSecret]);
    mkdirSync(dirname(resolvedReportPath), { recursive: true });
    writeFileSync(resolvedReportPath, serialized);

    console.log("\n[run-matrix] Summary:");
    for (const p of pairResults) {
      const tags = p.boundaries.find((b) => b.boundary === "get_tags");
      console.log(
        `  ${p.pair.label.padEnd(28)} kind=${p.pair.kind.padEnd(18)} static=${p.staticHttpCompat.directionVerdict.padEnd(10)} tags_status=${tags.status} tags_decode=${tags.decoderResult.ok ? "ok" : "mismatch"} ui="${tags.uiResult.displayedTag ?? tags.uiResult.sidebarText}"`,
      );
    }
    console.log(`[run-matrix] Wrote redacted report to ${resolvedReportPath}`);
    return report;
  } finally {
    process.removeListener("SIGINT", onSignal);
    process.removeListener("SIGTERM", onSignal);
    await cleanup();
  }
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  try {
    const opts = parseArgs(process.argv.slice(2));
    await runMatrix(opts);
  } catch (error) {
    console.error(error instanceof Error ? error.message : String(error));
    process.exit(1);
  }
}
