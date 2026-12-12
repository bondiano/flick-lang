// Unit tests for manifest integrity verification and telemetry secret redaction.
import assert from "node:assert/strict";
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";

import { assertNoSecretLeak, hashFile, redactHeaders, redactPayload } from "./common.mjs";
import { verifyManifest } from "./verify-manifest.mjs";

function makeFixtureArtifacts() {
  const dir = mkdtempSync(join(tmpdir(), "conduit-manifest-test-"));
  const serverDir = join(dir, "releases/v1/server/dist");
  const clientDir = join(dir, "releases/v1/client/dist/assets");
  mkdirSync(serverDir, { recursive: true });
  mkdirSync(clientDir, { recursive: true });

  const serverPath = join(serverDir, "flick-main");
  const openApiPath = join(dir, "releases/v1/openapi.json");
  const htmlPath = join(dir, "releases/v1/client/dist/index.html");
  const jsPath = join(clientDir, "index-abc.js");

  writeFileSync(serverPath, "fake-go-binary-v1");
  writeFileSync(openApiPath, JSON.stringify({ openapi: "3.1.0", paths: {} }));
  writeFileSync(htmlPath, "<!doctype html><div id='app'></div>");
  writeFileSync(jsPath, "console.log('v1');");

  const manifest = {
    schemaVersion: 1,
    releases: {
      v1: {
        id: "v1",
        serverBinary: { path: "releases/v1/server/dist/flick-main", ...hashFile(serverPath) },
        openapi: { path: "releases/v1/openapi.json", ...hashFile(openApiPath) },
        clientDir: "releases/v1/client/dist",
        clientAssets: [
          { path: "releases/v1/client/dist/assets/index-abc.js", ...hashFile(jsPath) },
          { path: "releases/v1/client/dist/index.html", ...hashFile(htmlPath) },
        ],
      },
    },
  };
  writeFileSync(join(dir, "manifest.json"), `${JSON.stringify(manifest, null, 2)}\n`);
  return { dir, serverPath, openApiPath, jsPath };
}

test("verifyManifest passes on unmodified artifacts and fails on tampered or untracked files", () => {
  const { dir, serverPath, openApiPath, jsPath } = makeFixtureArtifacts();
  try {
    const ok = verifyManifest({ artifactsDir: dir, releaseIds: ["v1"] });
    assert.equal(ok.ok, true);
    assert.equal(ok.checkedFiles, 4);

    // Tamper client asset
    writeFileSync(jsPath, "console.log('tampered');");
    assert.throws(() => verifyManifest({ artifactsDir: dir, releaseIds: ["v1"] }), /sha256 mismatch/);
    writeFileSync(jsPath, "console.log('v1');");

    // Tamper server binary
    writeFileSync(serverPath, "tampered-binary");
    assert.throws(() => verifyManifest({ artifactsDir: dir, releaseIds: ["v1"] }), /v1\.serverBinary/);
    writeFileSync(serverPath, "fake-go-binary-v1");

    // Tamper OpenAPI document
    writeFileSync(openApiPath, JSON.stringify({ openapi: "3.1.0", paths: { "/evil": {} } }));
    assert.throws(() => verifyManifest({ artifactsDir: dir, releaseIds: ["v1"] }), /v1\.openapi/);
    writeFileSync(openApiPath, JSON.stringify({ openapi: "3.1.0", paths: {} }));

    // Drop unexpected file into client/dist
    const extraPath = join(dir, "releases/v1/client/dist/injected.js");
    writeFileSync(extraPath, "alert(1)");
    assert.throws(() => verifyManifest({ artifactsDir: dir, releaseIds: ["v1"] }), /unexpected untracked asset/);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("redaction scrubs Authorization, token, password, JWT_SECRET, and JWTs while keeping 422 field errors", () => {
  const jwt = [
    Buffer.from(JSON.stringify({ alg: "HS256", typ: "JWT" })).toString("base64url"),
    Buffer.from(JSON.stringify({ sub: "compat-test-user" })).toString("base64url"),
    Buffer.from("synthetic-compat-signature").toString("base64url"),
  ].join(".");
  const marker = "synthetic-compat-marker-999";
  const samplePassword = "synthetic-input-value";

  const headers = redactHeaders({ Authorization: `Token ${jwt}`, "Content-Type": "application/json" }, [marker]);
  assert.equal(headers.authorization, "[REDACTED]");
  assert.equal(headers["content-type"], "application/json");

  const payload = redactPayload(
    {
      user: { username: "ada", password: samplePassword, token: jwt },
      errors: { password: ["can't be blank"], note: [`leaked ${marker}`] },
    },
    [marker],
  );
  assert.equal(payload.user.password, "[REDACTED]");
  assert.equal(payload.user.token, "[REDACTED]");
  assert.deepEqual(payload.errors.password, ["can't be blank"]);
  assert.deepEqual(payload.errors.note, ["leaked [REDACTED]"]);

  assertNoSecretLeak(JSON.stringify({ headers, payload }), [marker, samplePassword]);
  assert.throws(() => assertNoSecretLeak(`raw ${jwt}`, [marker]), /unredacted JWT/);
  assert.throws(() => assertNoSecretLeak(`raw ${marker}`, [marker]), /runtime secret leaked/);
});
