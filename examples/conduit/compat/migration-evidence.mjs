// Static `tools/http-compat` transition checks and unified redacted
// release-evidence assembly for `run-migration.mjs` (#1632).
import { spawnSync } from "node:child_process";
import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import process from "node:process";

import { hashFile, HTTP_COMPAT_CLI, REPO_ROOT } from "./common.mjs";

export const REQUIRED_RELEASES = Object.freeze(["v1", "v2-breaking", "v2-bridge", "v2-client", "v2.1-bridge"]);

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
  return { exitCode: res.status, report: JSON.parse(readFileSync(outPath, "utf8")) };
}

/**
 * Derive a Conduit dual-write OpenAPI 3.1 contract from the immutable `v1`
 * OpenAPI artifact by adding `items : List String` beside `tags : List String`
 * on `GET /api/tags` (`additionalProperties: false`).
 */
export function writeDerivedDualWriteSpec(v1OpenApiPath, outPath) {
  const doc = JSON.parse(readFileSync(v1OpenApiPath, "utf8"));
  const tagsSchema = doc.paths?.["/api/tags"]?.get?.responses?.["200"]?.content?.["application/json"]?.schema;
  if (!tagsSchema || typeof tagsSchema !== "object") {
    throw new Error(`Unable to locate GET /api/tags 200 schema in ${v1OpenApiPath}`);
  }
  const targetSchema =
    typeof tagsSchema.$ref === "string" && tagsSchema.$ref.startsWith("#/components/schemas/")
      ? doc.components?.schemas?.[tagsSchema.$ref.slice("#/components/schemas/".length)]
      : tagsSchema;
  if (!targetSchema || !targetSchema.properties?.tags) {
    throw new Error(`Unexpected GET /api/tags schema shape in ${v1OpenApiPath}`);
  }
  targetSchema.properties.items = structuredClone(targetSchema.properties.tags);
  if (Array.isArray(targetSchema.required) && !targetSchema.required.includes("items")) {
    targetSchema.required.push("items");
  }
  if (doc.info && typeof doc.info === "object") {
    doc.info.version = "2.0.0-dual-write";
  }
  mkdirSync(dirname(outPath), { recursive: true });
  writeFileSync(outPath, `${JSON.stringify(doc, null, 2)}\n`);
  return outPath;
}

export function summarizeCompatReport(id, baseLabel, candidateLabel, check) {
  const { report, exitCode } = check;
  const summarizeDirection = (dir) => ({
    verdict: dir.verdict,
    summary: dir.summary,
    breaking: dir.breaking.map((b) => ({
      kind: b.kind,
      method: b.method,
      route: b.route,
      status: b.status,
      field: b.field,
      rule: b.rule,
      ...(b.consumerClosed === undefined ? {} : { consumerClosed: b.consumerClosed }),
      reason: b.reason,
      minimalExchange: b.minimalExchange,
    })),
  });
  return {
    id,
    base: baseLabel,
    candidate: candidateLabel,
    cliExitCode: exitCode,
    verdict: report.verdict,
    waived: report.waived,
    tool: {
      name: report.tool.name,
      version: report.tool.version,
      expectedVersion: report.tool.expectedVersion,
      versionMatchesPin: report.tool.versionMatchesPin,
    },
    artifacts: {
      baseDigest: report.artifacts.base.artifactDigest,
      candidateDigest: report.artifacts.candidate.artifactDigest,
    },
    directions: {
      "old_client -> new_server": summarizeDirection(report.directions["old_client -> new_server"]),
      "new_client -> old_server": summarizeDirection(report.directions["new_client -> old_server"]),
    },
  };
}

export function runStaticContractSuite({ outDir, manifest, compatDir, flickBin, stdPath }) {
  const openApiOf = (id) => join(outDir, manifest.releases[id].openapi.path);

  // 1a. Blocked direct rollout: v1 <-> v2-breaking fails in BOTH simple orders
  const v1ToBreaking = runHttpCompatCheck({
    baseSpecPath: openApiOf("v1"),
    candidateSpecPath: openApiOf("v2-breaking"),
    outPath: join(compatDir, "migration-v1__v2-breaking.json"),
    flickBin,
    stdPath,
  });
  if (v1ToBreaking.exitCode !== 1 || v1ToBreaking.report.verdict !== "breaking") {
    throw new Error(`Expected v1 <-> v2-breaking to be breaking, got ${v1ToBreaking.report.verdict}`);
  }
  const oldToNewBreaking = v1ToBreaking.report.directions["old_client -> new_server"];
  const newToOldBreaking = v1ToBreaking.report.directions["new_client -> old_server"];
  if (oldToNewBreaking.verdict !== "breaking" || newToOldBreaking.verdict !== "breaking") {
    throw new Error("Expected v1 <-> v2-breaking to fail in BOTH old_client->new_server and new_client->old_server");
  }
  if (!oldToNewBreaking.breaking.every((b) => b.minimalExchange) || !newToOldBreaking.breaking.every((b) => b.minimalExchange)) {
    throw new Error("Expected minimal reproducing exchange for every v1 <-> v2-breaking finding");
  }

  // 1b. Blocked dual-write on closed v1 (`{ tags, items }`)
  const dualWriteSpecPath = writeDerivedDualWriteSpec(
    openApiOf("v1"),
    join(compatDir, "derived-v1-dual-write.openapi.json"),
  );
  const v1ToDualWrite = runHttpCompatCheck({
    baseSpecPath: openApiOf("v1"),
    candidateSpecPath: dualWriteSpecPath,
    outPath: join(compatDir, "migration-v1__v1-dual-write.json"),
    flickBin,
    stdPath,
  });
  if (v1ToDualWrite.exitCode !== 1 || v1ToDualWrite.report.verdict !== "breaking") {
    throw new Error(`Expected v1 <-> dual-write to fail closed v1 decoding, got ${v1ToDualWrite.report.verdict}`);
  }
  const dualOldToNew = v1ToDualWrite.report.directions["old_client -> new_server"];
  if (
    dualOldToNew.verdict !== "breaking" ||
    !dualOldToNew.breaking.some((b) => b.field === "items" && b.consumerClosed === true)
  ) {
    throw new Error("Expected dual-write old_client -> new_server to fail closed v1 decoding on field `items`");
  }

  // 2. Expand phase: v1 -> v2-bridge is compatible for old tabs, breaking for reverse
  const v1ToBridge = runHttpCompatCheck({
    baseSpecPath: openApiOf("v1"),
    candidateSpecPath: openApiOf("v2-bridge"),
    outPath: join(compatDir, "migration-v1__v2-bridge.json"),
    flickBin,
    stdPath,
  });
  if (v1ToBridge.report.directions["old_client -> new_server"].verdict !== "compatible") {
    throw new Error("Expected v1 -> v2-bridge expand phase to be compatible for old_client -> new_server");
  }
  const bridgeReverse = v1ToBridge.report.directions["new_client -> old_server"];
  if (
    bridgeReverse.verdict !== "breaking" ||
    !bridgeReverse.breaking.some(
      (b) => b.route === "/api/v2/tags" && b.rule === "api-path-removed-without-deprecation",
    )
  ) {
    throw new Error(
      `Expected v1 <-> v2-bridge reverse check to flag api-path-removed-without-deprecation on /api/v2/tags, got ${JSON.stringify(bridgeReverse.breaking)}`,
    );
  }

  // 3. Declared rollback floor: v2-bridge <-> v2.1-bridge compatible in BOTH directions
  const bridgeToV21 = runHttpCompatCheck({
    baseSpecPath: openApiOf("v2-bridge"),
    candidateSpecPath: openApiOf("v2.1-bridge"),
    outPath: join(compatDir, "migration-v2-bridge__v2.1-bridge.json"),
    flickBin,
    stdPath,
  });
  if (bridgeToV21.exitCode !== 0 || bridgeToV21.report.verdict !== "compatible") {
    throw new Error(
      `Expected v2-bridge <-> v2.1-bridge to be compatible in both directions, got ${bridgeToV21.report.verdict}`,
    );
  }

  // 4. Blocked rollback past declared floor: v2-client -> server-v1
  const v2ClientToV1 = runHttpCompatCheck({
    baseSpecPath: openApiOf("v2-client"),
    candidateSpecPath: openApiOf("v1"),
    outPath: join(compatDir, "migration-v2-client__v1.json"),
    flickBin,
    stdPath,
  });
  const pastFloorDir = v2ClientToV1.report.directions["old_client -> new_server"];
  if (
    pastFloorDir.verdict !== "breaking" ||
    !pastFloorDir.breaking.some(
      (b) => b.route === "/api/v2/tags" && b.rule === "api-path-removed-without-deprecation",
    )
  ) {
    throw new Error(
      `Expected v2-client -> v1 to fail with api-path-removed-without-deprecation on /api/v2/tags, got ${JSON.stringify(pastFloorDir.breaking)}`,
    );
  }

  return {
    v1ToBreaking: summarizeCompatReport("v1__v2-breaking", "v1", "v2-breaking", v1ToBreaking),
    v1ToDualWrite: summarizeCompatReport("v1__v1-dual-write", "v1", "v1-dual-write", v1ToDualWrite),
    v1ToBridge: summarizeCompatReport("v1__v2-bridge", "v1", "v2-bridge", v1ToBridge),
    bridgeToV21: summarizeCompatReport("v2-bridge__v2.1-bridge", "v2-bridge", "v2.1-bridge", bridgeToV21),
    v2ClientToV1: summarizeCompatReport("v2-client__v1", "v2-client", "v1", v2ClientToV1),
  };
}

export function summarizeMatrixReportIfPresent(outDir) {
  const matrixReportPath = join(outDir, "matrix-report.json");
  if (!existsSync(matrixReportPath)) return null;
  const report = JSON.parse(readFileSync(matrixReportPath, "utf8"));
  return {
    included: true,
    reportSha256: hashFile(matrixReportPath).sha256,
    overallPassed: Boolean(report.overallPassed),
    pairCount: Array.isArray(report.pairs) ? report.pairs.length : 0,
    pairs: (report.pairs ?? []).map((p) => {
      const tags = (p.boundaries ?? []).find((b) => b.boundary === "get_tags");
      return {
        label: p.pair.label,
        kind: p.pair.kind,
        manifestVerified: p.artifacts?.manifestVerified ?? false,
        staticVerdict: p.staticHttpCompat?.directionVerdict ?? null,
        runtimeMatchesStatic: p.runtimeMatchesStatic,
        tagsStatus: tags?.status ?? null,
        tagsDecodeOk: tags?.decoderResult?.ok ?? null,
        pageErrorCount: (p.pageErrors ?? []).length,
      };
    }),
    bridgeRollbackCheck: report.bridgeRollbackCheck ?? null,
  };
}

export function buildEvidenceBundle({ outDir, manifest, contractChecks, matrixSummary, migrationTelemetry }) {
  return {
    schemaVersion: 1,
    generatedAt: new Date().toISOString(),
    gitRevision: manifest.gitRevision,
    tools: manifest.tools,
    policy: {
      releaseOrder: ["v1", "v2-bridge (server expand)", "v2-client (client cutover)", "deprecate & retire /api/tags"],
      declaredRollbackFloor: "v2-bridge",
      retirementCondition:
        "Zero observed GET /api/tags traffic beyond maximum browser tab TTL and CDN/browser cache max-age after v2-client cutover.",
    },
    artifacts: {
      manifestVerified: true,
      manifestSha256: hashFile(join(outDir, "manifest.json")).sha256,
      releases: Object.fromEntries(
        REQUIRED_RELEASES.map((id) => {
          const rel = manifest.releases[id];
          return [
            id,
            {
              apiVersion: rel.apiVersion,
              contractKind: rel.contractKind,
              tagsRoute: rel.tagsRoute,
              tagsField: rel.tagsField,
              sourceDigest: rel.sourceDigest,
              serverBinarySha256: rel.serverBinary.sha256,
              openapiSha256: rel.openapi.sha256,
              clientAssetCount: rel.clientAssets.length,
            },
          ];
        }),
      ),
    },
    contractChecks,
    matrixSummary,
    migrationAndRollback: migrationTelemetry,
    redaction: {
      enforced: true,
      scrubbedFields: [
        "authorization",
        "token",
        "password",
        "password_hash",
        "jwt_secret",
        "secret",
        "cookie",
        "set-cookie",
        "x-api-key",
      ],
      zeroLiveCredentials: true,
      zeroCustomerPayloads: true,
    },
    overallPassed: true,
  };
}
