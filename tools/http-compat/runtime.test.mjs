// Runtime Flick decoder validation (JS and Go) and real Conduit Go OpenAPI export tests.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";

import { checkContracts } from "./cli.mjs";
import { loadOrExportContract, REPO_ROOT, resolveFlickBin } from "./export.mjs";

const TOOL_DIR = dirname(fileURLToPath(import.meta.url));
const FIXTURES_DIR = join(TOOL_DIR, "fixtures");
const FLICK_BIN = resolveFlickBin();
const STD_PATH = process.env.FLICK_STD_PATH ?? join(REPO_ROOT, "packages/std");

const fixtureDir = (name) => join(FIXTURES_DIR, name);

const tmpBase = join(REPO_ROOT, "target/tmp");
mkdirSync(tmpBase, { recursive: true });
const workRoot = mkdtempSync(join(tmpBase, "flick-http-compat-runtime-"));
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

test("real Flick decoder validation: synthesized minimal exchanges match actual JS and Go decoders", () => {
  const exportedTagsClosed = exportFixture("tags-closed");
  const exportedTagsRenamed = exportFixture("tags-renamed");
  const exportedTagsExtra = exportFixture("tags-extra");
  const exportedTagsDualWrite = exportFixture("tags-dual-write");
  const exportedReqClosedV1 = exportFixture("requests", "Requests.Api.closed_v1");
  const exportedReqV2 = exportFixture("requests", "Requests.Api.v2");

  const renamedReport = checkContracts({ base: exportedTagsClosed.specPath, candidate: exportedTagsRenamed.specPath });
  const extraReport = checkContracts({ base: exportedTagsClosed.specPath, candidate: exportedTagsExtra.specPath });
  const dualReport = checkContracts({ base: exportedTagsClosed.specPath, candidate: exportedTagsDualWrite.specPath });
  const reqClosedReport = checkContracts({ base: exportedReqClosedV1.specPath, candidate: exportedReqV2.specPath });

  const cases = [
    {
      name: "unchanged_closed_ok",
      codec: "Closed.tags_json",
      payload: { tags: [] },
      expectOk: true,
    },
    {
      name: "renamed_old_client_rejects_new_server",
      codec: "Closed.tags_json",
      payload: renamedReport.directions["old_client -> new_server"].breaking[0].minimalExchange.response.body,
      expectOk: false,
      expectIssueContains: "items: an unknown key",
    },
    {
      name: "renamed_new_client_rejects_old_server",
      codec: "Renamed.tags_json",
      payload: renamedReport.directions["new_client -> old_server"].breaking[0].minimalExchange.response.body,
      expectOk: false,
      expectIssueContains: "tags: an unknown key",
    },
    {
      name: "extra_old_client_rejects_new_server",
      codec: "Closed.tags_json",
      payload: extraReport.directions["old_client -> new_server"].breaking[0].minimalExchange.response.body,
      expectOk: false,
      expectIssueContains: "count: an unknown key",
    },
    {
      name: "extra_new_client_rejects_old_server",
      codec: "Extra.tags_json",
      payload: extraReport.directions["new_client -> old_server"].breaking[0].minimalExchange.response.body,
      expectOk: false,
      expectIssueContains: "count: a missing key",
    },
    {
      name: "dual_write_old_client_rejects_new_server",
      codec: "Closed.tags_json",
      payload: dualReport.directions["old_client -> new_server"].breaking[0].minimalExchange.response.body,
      expectOk: false,
      expectIssueContains: "items: an unknown key",
    },
    {
      name: "dual_write_new_client_rejects_old_server",
      codec: "Dual.tags_json",
      payload: dualReport.directions["new_client -> old_server"].breaking[0].minimalExchange.response.body,
      expectOk: false,
      expectIssueContains: "items: a missing key",
    },
    {
      name: "open_consumer_accepts_extra_count",
      codec: "Open.tags_json",
      payload: extraReport.directions["old_client -> new_server"].breaking[0].minimalExchange.response.body,
      expectOk: true,
    },
    {
      name: "closed_server_rejects_removed_request_field",
      codec: "Req.closed_v1_json",
      payload: reqClosedReport.directions["new_client -> old_server"].breaking[0].minimalExchange.request.body,
      expectOk: false,
      expectIssueContains: "summary: an unknown key",
    },
    {
      name: "open_server_accepts_removed_request_field",
      codec: "Req.open_v1_json",
      payload: reqClosedReport.directions["new_client -> old_server"].breaking[0].minimalExchange.request.body,
      expectOk: true,
    },
  ];

  const harnessDir = join(workRoot, "decoder-harness");
  const writeMod = (relPath, content) => {
    const full = join(harnessDir, relPath);
    mkdirSync(dirname(full), { recursive: true });
    writeFileSync(full, content);
  };

  const renamespace = (srcPath, modName) =>
    readFileSync(srcPath, "utf8").replace(/^module\s+[A-Za-z0-9_.]+/m, `module ${modName}`);

  writeMod("src/Closed.fl", renamespace(join(fixtureDir("tags-closed"), "src/Contract/Api.fl"), "Closed"));
  writeMod("src/Renamed.fl", renamespace(join(fixtureDir("tags-renamed"), "src/Contract/Api.fl"), "Renamed"));
  writeMod("src/Extra.fl", renamespace(join(fixtureDir("tags-extra"), "src/Contract/Api.fl"), "Extra"));
  writeMod("src/Dual.fl", renamespace(join(fixtureDir("tags-dual-write"), "src/Contract/Api.fl"), "Dual"));
  writeMod("src/Open.fl", renamespace(join(fixtureDir("tags-open"), "src/Contract/Api.fl"), "Open"));
  writeMod("src/Req.fl", renamespace(join(fixtureDir("requests"), "src/Requests/Api.fl"), "Req"));

  const flickStr = (s) => JSON.stringify(s);
  const lines = cases.map(
    (c) => `  Platform.stdout_line (${flickStr(c.name)} ++ "|" ++ check ${c.codec} ${flickStr(JSON.stringify(c.payload))})`,
  );

  writeMod(
    "src/Main.fl",
    `module Main exposing (main)

import Codec
import Host
import Json
import Platform
import Closed
import Renamed
import Extra
import Dual
import Open
import Req

check : PureCodec Json a -> String -> String
let check wire text =
  match Json.parse text with
  | Err _ -> "PARSE_ERR"
  | Ok input ->
    match Codec.decode_result wire input with
    | Ok _ -> "OK"
    | Err (SchemaError issues) ->
      "ERR:" ++ String.join "; " (List.map (_1.path ++ ": " ++ _1.message) issues)

main : Unit ->{Host.Console; AppError} Unit
let main () =
${lines.join("\n")}
`,
  );

  writeMod(
    "flick.toml",
    `schema-version = 1

[tools]
"flick/go" = ["go"]

[project]
kind = "app"
entry = "Main"

[dependencies]
std = "0.5.0"
void-http = "0.5.0"

[target.js]
runtime = "effect"
`,
  );

  for (const target of ["js", "go"]) {
    const res = spawnSync(FLICK_BIN, ["run", "--target", target], {
      cwd: harnessDir,
      env: { ...process.env, FLICK_STD_PATH: STD_PATH, NO_COLOR: "1" },
      encoding: "utf8",
      maxBuffer: 16 << 20,
    });
    assert.equal(res.status, 0, `flick run --target ${target} failed:\n${res.stderr}\n${res.stdout}`);

    const outputs = new Map(
      res.stdout
        .trim()
        .split(/\r?\n/)
        .filter(Boolean)
        .map((line) => {
          const idx = line.indexOf("|");
          return [line.slice(0, idx), line.slice(idx + 1)];
        }),
    );

    for (const c of cases) {
      const actual = outputs.get(c.name);
      assert.ok(actual !== undefined, `[${target}] missing result for ${c.name}`);
      if (c.expectOk) {
        assert.equal(actual, "OK", `[${target}] ${c.name}: expected OK, got ${actual}`);
      } else {
        assert.ok(actual.startsWith("ERR:"), `[${target}] ${c.name}: expected ERR, got ${actual}`);
        assert.ok(
          actual.includes(c.expectIssueContains),
          `[${target}] ${c.name}: expected issue containing "${c.expectIssueContains}", got "${actual}"`,
        );
      }
    }
  }
});

test("real Conduit server (examples/conduit/server) exports on Go with optional fields and self-checks compatible", () => {
  const conduitServerDir = resolve(REPO_ROOT, "examples/conduit/server");
  const conduitSpecOut = join(workRoot, "conduit.openapi.json");
  const exported = loadOrExportContract({
    input: conduitServerDir,
    api: "Conduit.Server.Routes.api",
    outFile: conduitSpecOut,
    flickBin: FLICK_BIN,
    stdPath: STD_PATH,
  });
  assert.equal(exported.ok, true);
  assert.equal(exported.verdict, "ok");
  assert.equal(exported.unknowns.length, 0);
  assert.match(exported.artifact.artifactDigest, /^[0-9a-f]{64}$/);
  assert.match(exported.artifact.sourceDigest, /^[0-9a-f]{64}$/);

  const newUserSchema = exported.spec.paths["/api/users"].post.requestBody.content["application/json"].schema.properties.user;
  assert.deepEqual(newUserSchema.required, []);
  assert.equal(newUserSchema.additionalProperties, false);

  const listQueryParams = exported.spec.paths["/api/articles"].get.parameters.filter((p) => p.in === "query");
  assert.ok(listQueryParams.length >= 5);
  for (const param of listQueryParams) {
    assert.equal(param.required, false, `Conduit query param ${param.name} must be optional`);
  }

  const tags200 = exported.spec.paths["/api/tags"].get.responses["200"].content["application/json"].schema;
  assert.deepEqual(tags200.required, ["tags"]);
  assert.equal(tags200.additionalProperties, false);

  const report = checkContracts({
    base: exported.specPath,
    candidate: exported.specPath,
  });
  assert.equal(report.verdict, "compatible");
  assert.equal(report.exitCode, 0);
  assert.equal(report.directions["old_client -> new_server"].verdict, "compatible");
  assert.equal(report.directions["new_client -> old_server"].verdict, "compatible");
});
