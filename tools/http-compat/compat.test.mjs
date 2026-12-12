// Contract pair, opaque-codec waiver, and CLI exit-code tests for tools/http-compat.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";

import { checkContracts } from "./cli.mjs";
import { loadOrExportContract, REPO_ROOT, resolveFlickBin } from "./export.mjs";

const TOOL_DIR = dirname(fileURLToPath(import.meta.url));
const FIXTURES_DIR = join(TOOL_DIR, "fixtures");
const CLI_PATH = join(TOOL_DIR, "cli.mjs");
const FLICK_BIN = resolveFlickBin();
const STD_PATH = process.env.FLICK_STD_PATH ?? join(REPO_ROOT, "packages/std");

const fixtureDir = (name) => join(FIXTURES_DIR, name);

const tmpBase = join(REPO_ROOT, "target/tmp");
mkdirSync(tmpBase, { recursive: true });
const workRoot = mkdtempSync(join(tmpBase, "flick-http-compat-test-"));
test.after(() => {
  rmSync(workRoot, { recursive: true, force: true });
});

function exportFixture(name, api = "Contract.Api.api") {
  const outFile = join(workRoot, `${name}-${api.replaceAll(".", "_")}.openapi.json`);
  return loadOrExportContract({
    input: fixtureDir(name),
    api,
    outFile,
    flickBin: FLICK_BIN,
    stdPath: STD_PATH,
  });
}

const exportedTagsClosed = exportFixture("tags-closed");
const exportedTagsRenamed = exportFixture("tags-renamed");
const exportedTagsExtra = exportFixture("tags-extra");
const exportedTagsDualWrite = exportFixture("tags-dual-write");
const exportedTagsAdditive = exportFixture("tags-additive-route");
const exportedTagsOpen = exportFixture("tags-open");
const exportedTagsTypedError = exportFixture("tags-typed-error");
const exportedReqClosedV1 = exportFixture("requests", "Requests.Api.closed_v1");
const exportedReqOpenV1 = exportFixture("requests", "Requests.Api.open_v1");
const exportedReqV2 = exportFixture("requests", "Requests.Api.v2");

test("1. unchanged closed { tags : List String } is compatible in both directions", () => {
  const report = checkContracts({
    base: exportedTagsClosed.specPath,
    candidate: exportedTagsClosed.specPath,
    flickBin: FLICK_BIN,
    stdPath: STD_PATH,
  });
  assert.equal(report.verdict, "compatible");
  assert.equal(report.waived, false);
  assert.equal(report.exitCode, 0);
  assert.equal(report.tool.name, "oasdiff");
  assert.equal(report.tool.expectedVersion, "1.38.0");
  assert.equal(report.tool.version, "1.38.0");
  assert.equal(report.tool.versionMatchesPin, true);
  assert.ok(report.tool.limitations.length >= 4);
  assert.match(report.artifacts.base.artifactDigest, /^[0-9a-f]{64}$/);
  assert.equal(report.artifacts.base.artifactDigest, report.artifacts.candidate.artifactDigest);

  for (const dir of ["old_client -> new_server", "new_client -> old_server"]) {
    assert.equal(report.directions[dir].verdict, "compatible");
    assert.deepEqual(report.directions[dir].summary, {
      request: "compatible",
      success: "compatible",
      typed_error: "compatible",
    });
    assert.equal(report.directions[dir].breaking.length, 0);
  }
});

test("2. renamed closed { tags } -> { items } breaks both directions with minimal exchanges", () => {
  const report = checkContracts({
    base: exportedTagsClosed.specPath,
    candidate: exportedTagsRenamed.specPath,
  });
  assert.equal(report.verdict, "breaking");
  assert.equal(report.exitCode, 1);

  const oldToNew = report.directions["old_client -> new_server"];
  assert.equal(oldToNew.verdict, "breaking");
  assert.equal(oldToNew.summary.success, "breaking");
  assert.equal(oldToNew.summary.request, "compatible");
  assert.equal(oldToNew.summary.typed_error, "compatible");
  const oldToNewFields = new Set(oldToNew.breaking.map((b) => b.field));
  assert.ok(oldToNewFields.has("tags"), `expected tags in ${[...oldToNewFields]}`);
  assert.ok(oldToNewFields.has("items"), `expected items in ${[...oldToNewFields]}`);
  for (const b of oldToNew.breaking) {
    assert.equal(b.method, "GET");
    assert.equal(b.route, "/api/tags");
    assert.equal(b.status, 200);
    assert.equal(b.kind, "success");
    assert.deepEqual(b.minimalExchange.response.body, { items: [] });
  }

  const newToOld = report.directions["new_client -> old_server"];
  assert.equal(newToOld.verdict, "breaking");
  const newToOldFields = new Set(newToOld.breaking.map((b) => b.field));
  assert.ok(newToOldFields.has("items"));
  assert.ok(newToOldFields.has("tags"));
  for (const b of newToOld.breaking) {
    assert.equal(b.method, "GET");
    assert.equal(b.route, "/api/tags");
    assert.equal(b.status, 200);
    assert.deepEqual(b.minimalExchange.response.body, { tags: [] });
  }
});

test("3. extra field { tags; count : Int } on closed response breaks both directions", () => {
  const report = checkContracts({
    base: exportedTagsClosed.specPath,
    candidate: exportedTagsExtra.specPath,
  });
  assert.equal(report.verdict, "breaking");
  assert.equal(report.exitCode, 1);

  const oldToNew = report.directions["old_client -> new_server"];
  assert.equal(oldToNew.verdict, "breaking");
  assert.equal(oldToNew.breaking.length, 1);
  assert.equal(oldToNew.breaking[0].field, "count");
  assert.equal(oldToNew.breaking[0].rule, "response-required-property-added");
  assert.equal(oldToNew.breaking[0].consumerClosed, true);
  assert.match(oldToNew.breaking[0].reason, /count: an unknown key/);
  assert.deepEqual(oldToNew.breaking[0].minimalExchange.response.body, { tags: [], count: 0 });

  const newToOld = report.directions["new_client -> old_server"];
  assert.equal(newToOld.verdict, "breaking");
  assert.equal(newToOld.breaking.length, 1);
  assert.equal(newToOld.breaking[0].field, "count");
  assert.equal(newToOld.breaking[0].rule, "response-required-property-removed");
  assert.match(newToOld.breaking[0].reason, /count: a missing key/);
  assert.deepEqual(newToOld.breaking[0].minimalExchange.response.body, { tags: [] });
});

test("4. dual-write { tags; items } still breaks closed old_client -> new_server", () => {
  const report = checkContracts({
    base: exportedTagsClosed.specPath,
    candidate: exportedTagsDualWrite.specPath,
  });
  assert.equal(report.verdict, "breaking");
  assert.equal(report.exitCode, 1);

  const oldToNew = report.directions["old_client -> new_server"];
  assert.equal(oldToNew.verdict, "breaking");
  assert.equal(oldToNew.breaking.length, 1);
  assert.equal(oldToNew.breaking[0].field, "items");
  assert.equal(oldToNew.breaking[0].consumerClosed, true);
  assert.match(oldToNew.breaking[0].reason, /items: an unknown key/);
  assert.deepEqual(oldToNew.breaking[0].minimalExchange.response.body, { tags: [], items: [] });

  const newToOld = report.directions["new_client -> old_server"];
  assert.equal(newToOld.verdict, "breaking");
  assert.equal(newToOld.breaking[0].field, "items");
  assert.deepEqual(newToOld.breaking[0].minimalExchange.response.body, { tags: [] });
});

test("5a. genuinely compatible additive route GET /api/v2/tags is compatible old->new and breaking new->old", () => {
  const report = checkContracts({
    base: exportedTagsClosed.specPath,
    candidate: exportedTagsAdditive.specPath,
  });
  assert.equal(report.directions["old_client -> new_server"].verdict, "compatible");
  assert.equal(report.directions["old_client -> new_server"].breaking.length, 0);

  const newToOld = report.directions["new_client -> old_server"];
  assert.equal(newToOld.verdict, "breaking");
  assert.equal(newToOld.summary.request, "breaking");
  assert.equal(newToOld.breaking[0].method, "GET");
  assert.equal(newToOld.breaking[0].route, "/api/v2/tags");
  assert.equal(newToOld.breaking[0].minimalExchange.request.path, "/api/v2/tags");
  assert.equal(newToOld.breaking[0].minimalExchange.response.status, 404);
});

test("5b. open consumer (ignore_extra_fields) accepts extra count in old_client -> new_server", () => {
  const report = checkContracts({
    base: exportedTagsOpen.specPath,
    candidate: exportedTagsExtra.specPath,
  });
  const oldToNew = report.directions["old_client -> new_server"];
  assert.equal(oldToNew.verdict, "compatible");
  assert.equal(oldToNew.breaking.length, 0);
  assert.ok(
    oldToNew.compatible.some((c) => c.field === "count" && c.consumerClosed === false),
    `expected open consumer compatible record for count: ${JSON.stringify(oldToNew.compatible)}`,
  );

  const newToOld = report.directions["new_client -> old_server"];
  assert.equal(newToOld.verdict, "breaking");
  assert.equal(newToOld.breaking[0].field, "count");
});

test("request provider/consumer swap: closed server rejects removed request field; open server accepts it", () => {
  const closedReport = checkContracts({
    base: exportedReqClosedV1.specPath,
    candidate: exportedReqV2.specPath,
  });
  assert.equal(closedReport.directions["old_client -> new_server"].verdict, "compatible");
  const closedRollback = closedReport.directions["new_client -> old_server"];
  assert.equal(closedRollback.verdict, "breaking");
  assert.equal(closedRollback.summary.request, "breaking");
  assert.equal(closedRollback.summary.success, "compatible");
  assert.equal(closedRollback.breaking[0].kind, "request");
  assert.equal(closedRollback.breaking[0].field, "summary");
  assert.equal(closedRollback.breaking[0].rule, "request-property-removed");
  assert.equal(closedRollback.breaking[0].consumerClosed, true);
  assert.deepEqual(closedRollback.breaking[0].minimalExchange.request.body, {
    title: "example",
    summary: "example",
  });

  const openReport = checkContracts({
    base: exportedReqOpenV1.specPath,
    candidate: exportedReqV2.specPath,
  });
  assert.equal(openReport.verdict, "compatible");
  assert.equal(openReport.exitCode, 0);
  assert.equal(openReport.directions["old_client -> new_server"].verdict, "compatible");
  assert.equal(openReport.directions["new_client -> old_server"].verdict, "compatible");
});

test("typed error separation: adding 422 typed error breaks old_client -> new_server only", () => {
  const report = checkContracts({
    base: exportedTagsClosed.specPath,
    candidate: exportedTagsTypedError.specPath,
  });
  const oldToNew = report.directions["old_client -> new_server"];
  assert.equal(oldToNew.verdict, "breaking");
  assert.equal(oldToNew.summary.request, "compatible");
  assert.equal(oldToNew.summary.success, "compatible");
  assert.equal(oldToNew.summary.typed_error, "breaking");
  assert.equal(oldToNew.breaking.length, 1);
  assert.equal(oldToNew.breaking[0].kind, "typed_error");
  assert.equal(oldToNew.breaking[0].status, 422);
  assert.equal(oldToNew.breaking[0].rule, "response-non-success-status-added");
  assert.equal(oldToNew.breaking[0].minimalExchange.response.status, 422);
  assert.deepEqual(oldToNew.breaking[0].minimalExchange.response.body, {
    _tag: "InvalidFilter",
    _0: { reason: "example" },
  });

  assert.equal(report.directions["new_client -> old_server"].verdict, "compatible");
});

test("6. opaque and unsupported codecs report unknown (exit 2 unwaived, verdict=unknown+waived=true with active waiver)", () => {
  const opaqueCases = [
    { api: "Opaque.Api.transform_result_api", expectedReason: /fallible transformation/ },
    { api: "Opaque.Api.schema_opaque_api", expectedReason: /custom opaque token/ },
    { api: "Opaque.Api.schema_unknown_api", expectedReason: /Unknown value accepts anything/ },
  ];

  for (const { api, expectedReason } of opaqueCases) {
    const report = checkContracts({
      base: exportedTagsClosed.specPath,
      candidate: fixtureDir("opaque"),
      candidateApi: api,
      flickBin: FLICK_BIN,
      stdPath: STD_PATH,
    });
    assert.equal(report.verdict, "unknown", api);
    assert.equal(report.waived, false, api);
    assert.equal(report.exitCode, 2, api);
    assert.equal(report.artifacts.candidate.artifactDigest, null, api);
    assert.match(report.artifacts.candidate.sourceDigest, /^[0-9a-f]{64}$/, api);
    assert.equal(report.unknowns.length, 1, api);
    assert.equal(report.unknowns[0].code, "FLICK-D008", api);
    assert.match(report.unknowns[0].path, /^tags\.list\.success/, api);
    assert.match(report.unknowns[0].reason, expectedReason, api);
    assert.match(report.unknowns[0].sourceSpan, /src\/Opaque\/Api\.fl:\d+:\d+/, api);
  }

  const activeWaiver = {
    waivers: [
      {
        id: "W-001",
        match: { path: "tags.list.success", api: "Opaque.Api.transform_result_api" },
        owner: "api-team",
        reason: "Temporary transform_result codec verified by runtime HTTP suite.",
        expires: "2027-06-01",
      },
    ],
  };
  const waivedReport = checkContracts({
    base: exportedTagsClosed.specPath,
    candidate: fixtureDir("opaque"),
    candidateApi: "Opaque.Api.transform_result_api",
    waiverDoc: activeWaiver,
    now: new Date("2026-12-11T00:00:00Z"),
    flickBin: FLICK_BIN,
    stdPath: STD_PATH,
  });
  assert.equal(waivedReport.verdict, "unknown");
  assert.equal(waivedReport.waived, true);
  assert.equal(waivedReport.exitCode, 0);
  assert.equal(waivedReport.waivers.applied.length, 1);

  const expiredReport = checkContracts({
    base: exportedTagsClosed.specPath,
    candidate: fixtureDir("opaque"),
    candidateApi: "Opaque.Api.transform_result_api",
    waiverDoc: activeWaiver,
    now: new Date("2028-01-01T00:00:00Z"),
    flickBin: FLICK_BIN,
    stdPath: STD_PATH,
  });
  assert.equal(expiredReport.verdict, "unknown");
  assert.equal(expiredReport.waived, false);
  assert.equal(expiredReport.exitCode, 2);
  assert.equal(expiredReport.waivers.expired.length, 1);

  const bareSpecPath = join(workRoot, "bare-schema.openapi.json");
  writeFileSync(
    bareSpecPath,
    JSON.stringify({
      openapi: "3.1.0",
      info: { title: "Bare", version: "1.0.0" },
      paths: {
        "/api/raw": {
          get: {
            operationId: "raw.get",
            parameters: [],
            responses: {
              "200": {
                description: "Success",
                content: { "application/json": { schema: {} } },
              },
            },
          },
        },
      },
    }),
  );
  const bareReport = checkContracts({ base: bareSpecPath, candidate: bareSpecPath });
  assert.equal(bareReport.verdict, "unknown");
  assert.equal(bareReport.waived, false);
  assert.equal(bareReport.exitCode, 2);
  assert.ok(bareReport.unknowns.some((u) => u.kind === "unrepresentable_schema" && u.route === "/api/raw"));
});

test("nested array item extra field on closed consumer is breaking with concrete element in minimalExchange", () => {
  const mkArticles = (itemProps, required) => ({
    openapi: "3.1.0",
    info: { title: "Articles", version: "1.0.0" },
    paths: {
      "/api/articles": {
        get: {
          operationId: "articles.list",
          parameters: [],
          responses: {
            "200": {
              description: "Success",
              content: {
                "application/json": {
                  schema: {
                    type: "object",
                    properties: {
                      articles: {
                        type: "array",
                        items: {
                          type: "object",
                          properties: itemProps,
                          required,
                          additionalProperties: false,
                        },
                      },
                    },
                    required: ["articles"],
                    additionalProperties: false,
                  },
                },
              },
            },
          },
        },
      },
    },
  });
  const basePath = join(workRoot, "articles-v1.openapi.json");
  const candPath = join(workRoot, "articles-v2.openapi.json");
  writeFileSync(basePath, JSON.stringify(mkArticles({ slug: { type: "string" } }, ["slug"])));
  writeFileSync(
    candPath,
    JSON.stringify(mkArticles({ slug: { type: "string" }, extra: { type: "string" } }, ["slug", "extra"])),
  );

  const report = checkContracts({ base: basePath, candidate: candPath });
  const oldToNew = report.directions["old_client -> new_server"];
  assert.equal(oldToNew.verdict, "breaking");
  assert.equal(oldToNew.breaking[0].field, "articles[].extra");
  assert.deepEqual(oldToNew.breaking[0].minimalExchange.response.body, {
    articles: [{ slug: "example", extra: "example" }],
  });
});

test("CLI exit codes: 0 compatible, 1 breaking, 2 unwaived unknown, 0 waived unknown (verdict stays unknown)", () => {
  const runCli = (args) =>
    spawnSync(process.execPath, [CLI_PATH, ...args], {
      cwd: REPO_ROOT,
      env: { ...process.env, FLICK_BIN, FLICK_STD_PATH: STD_PATH },
      encoding: "utf8",
      maxBuffer: 16 << 20,
    });

  const okOut = join(workRoot, "cli-ok.json");
  const okRes = runCli([
    "check",
    "--base",
    fixtureDir("tags-closed"),
    "--candidate",
    fixtureDir("tags-closed"),
    "--api",
    "Contract.Api.api",
    "--out",
    okOut,
  ]);
  assert.equal(okRes.status, 0, okRes.stderr + okRes.stdout);
  assert.equal(JSON.parse(readFileSync(okOut, "utf8")).verdict, "compatible");

  const breakOut = join(workRoot, "cli-break.json");
  const breakRes = runCli([
    "check",
    "--base",
    exportedTagsClosed.specPath,
    "--candidate",
    exportedTagsExtra.specPath,
    "--out",
    breakOut,
  ]);
  assert.equal(breakRes.status, 1, breakRes.stderr + breakRes.stdout);
  assert.equal(JSON.parse(readFileSync(breakOut, "utf8")).verdict, "breaking");

  const unkOut = join(workRoot, "cli-unknown.json");
  const unkRes = runCli([
    "check",
    "--base",
    exportedTagsClosed.specPath,
    "--candidate",
    fixtureDir("opaque"),
    "--candidate-api",
    "Opaque.Api.schema_opaque_api",
    "--out",
    unkOut,
  ]);
  assert.equal(unkRes.status, 2, unkRes.stderr + unkRes.stdout);
  const unkReport = JSON.parse(readFileSync(unkOut, "utf8"));
  assert.equal(unkReport.verdict, "unknown");
  assert.equal(unkReport.waived, false);

  const waiverPath = join(workRoot, "waiver.json");
  writeFileSync(
    waiverPath,
    JSON.stringify({
      waivers: [
        {
          id: "W-CLI-1",
          match: { path: "tags.list.success", api: "Opaque.Api.schema_opaque_api" },
          owner: "conduit-maintainers",
          reason: "Opaque token verified by out-of-band contract test.",
          expires: "2027-12-31",
        },
      ],
    }),
  );
  const waivedOut = join(workRoot, "cli-waived.json");
  const waivedRes = runCli([
    "check",
    "--base",
    exportedTagsClosed.specPath,
    "--candidate",
    fixtureDir("opaque"),
    "--candidate-api",
    "Opaque.Api.schema_opaque_api",
    "--waiver",
    waiverPath,
    "--now",
    "2026-12-11T00:00:00Z",
    "--out",
    waivedOut,
  ]);
  assert.equal(waivedRes.status, 0, waivedRes.stderr + waivedRes.stdout);
  const waivedReport = JSON.parse(readFileSync(waivedOut, "utf8"));
  assert.equal(waivedReport.verdict, "unknown");
  assert.equal(waivedReport.waived, true);
});
