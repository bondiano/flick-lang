// Real Chromium Playwright suite demonstrating and verifying all four
// independent-release migration and rollback scenarios (#1632) over:
//   - Immutable prebuilt Conduit releases verified by SHA-256 manifest
//   - A same-origin zero-dep HTTP reverse proxy (`proxy.mjs`)
//   - Real Go HTTP servers sharing one isolated PostgreSQL database
import { readFileSync } from "node:fs";
import { join } from "node:path";
import process from "node:process";

import { expect, test } from "../client/node_modules/@playwright/test/index.mjs";
import { redactPayload } from "./common.mjs";
import { evaluateClientDecoder, parseJsonOrText } from "./decoder.mjs";
import {
  assertTagsExchange,
  attachTabCollector,
  flushTelemetry,
  launchVerifiedServer,
  MIGRATION_TAGS,
  publishAndReturnHomeViaSpa,
  refetchTagsOnHomeViaFavoriteMutation,
  registerViaSpa,
  releasePaths,
  seedInitialArticle,
  shutdownServer,
  verifyBlockedDirectRollout,
} from "./migration-helpers.mjs";
import { createMigrationProxy } from "./proxy.mjs";
import { stopServer } from "./runtime-env.mjs";
import { verifyManifest } from "./verify-manifest.mjs";

if (
  !process.env.COMPAT_MIGRATION_CONFIG_JSON ||
  !process.env.COMPAT_TELEMETRY_OUT ||
  !process.env.COMPAT_JWT_SECRET
) {
  throw new Error(
    "migration.spec.mjs must be launched by run-migration.mjs with COMPAT_MIGRATION_CONFIG_JSON, COMPAT_TELEMETRY_OUT, and COMPAT_JWT_SECRET",
  );
}

const CONFIG = JSON.parse(process.env.COMPAT_MIGRATION_CONFIG_JSON);
const TELEMETRY_OUT = process.env.COMPAT_TELEMETRY_OUT;
const JWT_SECRET = process.env.COMPAT_JWT_SECRET;
const RUNTIME_SECRETS = new Set([JWT_SECRET]);

const MANIFEST = JSON.parse(readFileSync(CONFIG.manifestPath, "utf8"));
const OPENAPI = Object.fromEntries(
  Object.entries(MANIFEST.releases).map(([id, rel]) => [
    id,
    JSON.parse(readFileSync(join(CONFIG.artifactsDir, rel.openapi.path), "utf8")),
  ]),
);

const telemetry = {
  schemaVersion: 1,
  generatedAt: new Date().toISOString(),
  rollbackFloor: "v2-bridge",
  scenarios: {},
  proxyTransitions: [],
  proxyApiTrace: [],
  exchanges: [],
  pageErrors: [],
};

const flush = (proxy = null) =>
  flushTelemetry({ telemetry, telemetryOut: TELEMETRY_OUT, runtimeSecrets: RUNTIME_SECRETS, proxy });

const pathsOf = (releaseId) => releasePaths(MANIFEST, CONFIG.artifactsDir, releaseId);

test.describe.serial("Conduit independent-release migration and rollback (#1632)", () => {
  const activeServers = new Set();
  let proxy = null;
  let proxyUrl = null;
  let currentServer = null;
  let contextA = null;
  let tabA = null;
  let collectorA = null;
  let contextB = null;
  let tabB = null;
  let collectorB = null;

  const startRelease = (releaseId) =>
    launchVerifiedServer({
      releaseId,
      manifest: MANIFEST,
      artifactsDir: CONFIG.artifactsDir,
      databaseUrl: CONFIG.databaseUrl,
      jwtSecret: JWT_SECRET,
      activeServers,
    });

  test.beforeAll(async () => {
    verifyManifest({
      artifactsDir: CONFIG.artifactsDir,
      releaseIds: ["v1", "v2-breaking", "v2-bridge", "v2-client", "v2.1-bridge"],
    });

    currentServer = await startRelease("v1");
    await seedInitialArticle(currentServer.baseUrl, MIGRATION_TAGS.initial, RUNTIME_SECRETS);

    proxy = createMigrationProxy({
      apiUpstream: currentServer.baseUrl,
      upstreamRelease: "v1",
      staticDir: pathsOf("v1").clientDir,
      staticRelease: "v1",
    });
    const bound = await proxy.start();
    proxyUrl = bound.url;
  });

  test.afterAll(async () => {
    try {
      if (collectorA) await collectorA.settle();
      if (collectorB) await collectorB.settle();
      flush(proxy);
    } finally {
      if (contextB) await contextB.close().catch(() => {});
      if (contextA) await contextA.close().catch(() => {});
      if (proxy) await proxy.close().catch(() => {});
      for (const child of [...activeServers]) {
        await stopServer(child).catch(() => {});
        activeServers.delete(child);
      }
    }
  });

  test("1. Blocked direct rollout: v1 <-> v2-breaking fails in both simple orders and dual-write fails closed v1", async () => {
    const breakingServer = await startRelease("v2-breaking");
    try {
      telemetry.scenarios.blockedDirectRollout = await verifyBlockedDirectRollout({
        v1BaseUrl: currentServer.baseUrl,
        breakingBaseUrl: breakingServer.baseUrl,
        openApiByRelease: OPENAPI,
        seedTag: MIGRATION_TAGS.initial,
        runtimeSecrets: RUNTIME_SECRETS,
      });
      flush(proxy);
    } finally {
      await shutdownServer(breakingServer, activeServers);
    }
  });

  test("2. Expand-phase server upgrade (v1 -> v2-bridge) while old v1 Tab A remains open without reloading", async ({
    browser,
  }) => {
    contextA = await browser.newContext({ baseURL: proxyUrl });
    tabA = await contextA.newPage();
    collectorA = attachTabCollector({
      page: tabA,
      tabName: "tab-a",
      clientRelease: "v1",
      openApiByRelease: OPENAPI,
      runtimeSecrets: RUNTIME_SECRETS,
      telemetry,
    });

    const initialTagsPromise = tabA.waitForResponse(
      (res) => res.request().method() === "GET" && new URL(res.url()).pathname === "/api/tags",
    );
    await tabA.goto("/", { waitUntil: "domcontentloaded" });
    const initialTags = await assertTagsExchange({
      response: await initialTagsPromise,
      clientRelease: "v1",
      openApiByRelease: OPENAPI,
      route: "/api/tags",
      expectedUpstream: "v1",
      expectedField: "tags",
      forbiddenField: "items",
      requiredTags: [MIGRATION_TAGS.initial],
      runtimeSecrets: RUNTIME_SECRETS,
    });

    const tagListA = tabA.locator(".sidebar .tag-list");
    await expect(tagListA.locator(".tag-pill", { hasText: MIGRATION_TAGS.initial })).toBeVisible();

    await tabA.evaluate(() => {
      globalThis.__conduitTabASentinel = "v1-tab-never-reloaded";
    });
    await registerViaSpa(tabA, "taba", "v1", RUNTIME_SECRETS);
    expect(collectorA.getLoadCount()).toBe(1);

    // Expand-phase upgrade: start server-v2-bridge on the SAME Postgres DB,
    // flip proxy `/api/*` -> `v2-bridge`, and stop `server-v1`. Tab A stays open.
    const serverV1 = currentServer;
    const serverV2Bridge = await startRelease("v2-bridge");
    proxy.setApiUpstream(serverV2Bridge.baseUrl, "v2-bridge");
    currentServer = serverV2Bridge;
    await shutdownServer(serverV1, activeServers);

    const { tagsRes: upgradedTagsRes } = await publishAndReturnHomeViaSpa(tabA, {
      title: "Expand Phase Article from Open v1 Tab",
      tag: MIGRATION_TAGS.afterUpgrade,
      expectedUpstream: "v2-bridge",
      expectedTagsPath: "/api/tags",
    });
    const upgradedTags = await assertTagsExchange({
      response: upgradedTagsRes,
      clientRelease: "v1",
      openApiByRelease: OPENAPI,
      route: "/api/tags",
      expectedUpstream: "v2-bridge",
      expectedField: "tags",
      forbiddenField: "items",
      requiredTags: [MIGRATION_TAGS.initial, MIGRATION_TAGS.afterUpgrade],
      runtimeSecrets: RUNTIME_SECRETS,
    });

    await expect(tagListA.locator(".tag-pill", { hasText: MIGRATION_TAGS.afterUpgrade })).toBeVisible();
    await expect(tagListA).not.toContainText("The tags cannot be loaded.");

    expect(collectorA.getLoadCount()).toBe(1);
    expect(await tabA.evaluate(() => globalThis.__conduitTabASentinel)).toBe("v1-tab-never-reloaded");
    await collectorA.settle();
    expect(collectorA.pageErrors).toEqual([]);

    telemetry.scenarios.expandPhaseUpgrade = {
      passed: true,
      tabA: {
        clientRelease: "v1",
        reloaded: false,
        loadCount: collectorA.getLoadCount(),
        sentinelPreserved: true,
        beforeUpgrade: initialTags.summary,
        afterUpgrade: { ...upgradedTags.summary, displayedTag: MIGRATION_TAGS.afterUpgrade },
      },
    };
    flush(proxy);
  });

  test("3. New v2-client Tab B + declared rollback (v2.1-bridge -> v2-bridge) while Tab A stays open", async ({
    browser,
  }) => {
    verifyManifest({ artifactsDir: CONFIG.artifactsDir, releaseIds: ["v2-client", "v2.1-bridge"] });
    const oldBridgeServer = currentServer;
    const serverV21 = await startRelease("v2.1-bridge");
    proxy.setApiUpstream(serverV21.baseUrl, "v2.1-bridge");
    proxy.setStaticDir(pathsOf("v2-client").clientDir, "v2-client");
    currentServer = serverV21;
    await shutdownServer(oldBridgeServer, activeServers);

    contextB = await browser.newContext({ baseURL: proxyUrl });
    tabB = await contextB.newPage();
    collectorB = attachTabCollector({
      page: tabB,
      tabName: "tab-b",
      clientRelease: "v2-client",
      openApiByRelease: OPENAPI,
      runtimeSecrets: RUNTIME_SECRETS,
      telemetry,
    });

    const v2InitialPromise = tabB.waitForResponse(
      (res) => res.request().method() === "GET" && new URL(res.url()).pathname === "/api/v2/tags",
    );
    await tabB.goto("/", { waitUntil: "domcontentloaded" });
    const tabBInitial = await assertTagsExchange({
      response: await v2InitialPromise,
      clientRelease: "v2-client",
      openApiByRelease: OPENAPI,
      route: "/api/v2/tags",
      expectedUpstream: "v2.1-bridge",
      expectedField: "items",
      forbiddenField: "tags",
      requiredTags: [MIGRATION_TAGS.initial, MIGRATION_TAGS.afterUpgrade],
      runtimeSecrets: RUNTIME_SECRETS,
    });

    const tagListB = tabB.locator(".sidebar .tag-list");
    await expect(tagListB.locator(".tag-pill", { hasText: MIGRATION_TAGS.afterUpgrade })).toBeVisible();
    await tabB.evaluate(() => {
      globalThis.__conduitTabBSentinel = "v2-client-tab-never-reloaded";
    });
    await registerViaSpa(tabB, "tabb", "v2.1-bridge", RUNTIME_SECRETS);
    expect(collectorB.getLoadCount()).toBe(1);

    // Declared rollback: roll server back from v2.1-bridge -> v2-bridge (declared floor).
    const rollbackFloorServer = await startRelease("v2-bridge");
    proxy.setApiUpstream(rollbackFloorServer.baseUrl, "v2-bridge");
    currentServer = rollbackFloorServer;
    await shutdownServer(serverV21, activeServers);

    const { tagsRes: tabBRollbackRes } = await publishAndReturnHomeViaSpa(tabB, {
      title: "Post Rollback Article from v2-client Tab B",
      tag: MIGRATION_TAGS.afterRollback,
      expectedUpstream: "v2-bridge",
      expectedTagsPath: "/api/v2/tags",
    });
    const tabBRollback = await assertTagsExchange({
      response: tabBRollbackRes,
      clientRelease: "v2-client",
      openApiByRelease: OPENAPI,
      route: "/api/v2/tags",
      expectedUpstream: "v2-bridge",
      expectedField: "items",
      forbiddenField: "tags",
      requiredTags: [MIGRATION_TAGS.afterRollback],
      runtimeSecrets: RUNTIME_SECRETS,
    });
    await expect(tagListB.locator(".tag-pill", { hasText: MIGRATION_TAGS.afterRollback })).toBeVisible();
    expect(collectorB.getLoadCount()).toBe(1);
    expect(await tabB.evaluate(() => globalThis.__conduitTabBSentinel)).toBe("v2-client-tab-never-reloaded");

    // Still-open Tab A (`v1` client) also succeeds against `v2-bridge` via `GET /api/tags`.
    const { tagsRes: tabARollbackRes } = await refetchTagsOnHomeViaFavoriteMutation(tabA, {
      expectedUpstream: "v2-bridge",
      expectedTagsPath: "/api/tags",
    });
    const tabARollback = await assertTagsExchange({
      response: tabARollbackRes,
      clientRelease: "v1",
      openApiByRelease: OPENAPI,
      route: "/api/tags",
      expectedUpstream: "v2-bridge",
      expectedField: "tags",
      forbiddenField: "items",
      requiredTags: [MIGRATION_TAGS.afterRollback, MIGRATION_TAGS.afterUpgrade],
      runtimeSecrets: RUNTIME_SECRETS,
    });

    const tagListA = tabA.locator(".sidebar .tag-list");
    await expect(tagListA.locator(".tag-pill", { hasText: MIGRATION_TAGS.afterRollback })).toBeVisible();
    expect(collectorA.getLoadCount()).toBe(1);
    expect(await tabA.evaluate(() => globalThis.__conduitTabASentinel)).toBe("v1-tab-never-reloaded");

    await collectorA.settle();
    await collectorB.settle();
    expect(collectorA.pageErrors).toEqual([]);
    expect(collectorB.pageErrors).toEqual([]);

    telemetry.scenarios.v2ClientAndDeclaredRollback = {
      passed: true,
      rollbackFrom: "v2.1-bridge",
      rollbackTo: "v2-bridge",
      tabBOnV21Bridge: { ...tabBInitial.summary, displayedTag: MIGRATION_TAGS.afterUpgrade },
      tabBAfterRollback: {
        ...tabBRollback.summary,
        reloaded: false,
        loadCount: collectorB.getLoadCount(),
        displayedTag: MIGRATION_TAGS.afterRollback,
      },
      tabAAfterRollback: {
        ...tabARollback.summary,
        reloaded: false,
        loadCount: collectorA.getLoadCount(),
        displayedTag: MIGRATION_TAGS.afterRollback,
      },
    };
    flush(proxy);
  });

  test("4. Blocked rollback past declared floor: v2-client -> server-v1 fails with 404 on GET /api/v2/tags", async () => {
    const floorServer = currentServer;
    const serverV1PastFloor = await startRelease("v1");
    proxy.setApiUpstream(serverV1PastFloor.baseUrl, "v1");
    currentServer = serverV1PastFloor;
    await shutdownServer(floorServer, activeServers);

    const { tagsRes: tabBPastFloorRes } = await refetchTagsOnHomeViaFavoriteMutation(tabB, {
      expectedUpstream: "v1",
      expectedTagsPath: "/api/v2/tags",
    });
    expect(tabBPastFloorRes.status()).toBe(404);
    expect(tabBPastFloorRes.headers()["x-conduit-upstream"]).toBe("v1");
    const tabBPastFloorBody = parseJsonOrText(await tabBPastFloorRes.text());
    const tabBPastFloorDecode = evaluateClientDecoder(
      OPENAPI["v2-client"],
      "v2-client",
      "GET",
      "/api/v2/tags",
      tabBPastFloorRes.status(),
      tabBPastFloorBody,
    );
    expect(tabBPastFloorDecode.ok).toBe(false);
    expect(tabBPastFloorDecode.kind).toBe("undeclared_status");
    expect(tabBPastFloorDecode.status).toBe(404);

    const tagListB = tabB.locator(".sidebar .tag-list");
    await expect(tagListB).toContainText("The tags cannot be loaded.");
    await expect(tagListB.locator(".tag-pill", { hasText: MIGRATION_TAGS.afterRollback })).toHaveCount(0);
    expect(collectorB.getLoadCount()).toBe(1);

    // Contrast: still-open Tab A (`v1` client) continues to succeed against `server-v1`.
    const { tagsRes: tabAPastFloorRes } = await refetchTagsOnHomeViaFavoriteMutation(tabA, {
      expectedUpstream: "v1",
      expectedTagsPath: "/api/tags",
    });
    const tabAPastFloor = await assertTagsExchange({
      response: tabAPastFloorRes,
      clientRelease: "v1",
      openApiByRelease: OPENAPI,
      route: "/api/tags",
      expectedUpstream: "v1",
      expectedField: "tags",
      forbiddenField: "items",
      requiredTags: [MIGRATION_TAGS.afterRollback],
      runtimeSecrets: RUNTIME_SECRETS,
    });

    const tagListA = tabA.locator(".sidebar .tag-list");
    await expect(tagListA.locator(".tag-pill", { hasText: MIGRATION_TAGS.afterRollback })).toBeVisible();
    expect(collectorA.getLoadCount()).toBe(1);

    await collectorA.settle();
    await collectorB.settle();
    expect(collectorA.pageErrors).toEqual([]);
    expect(collectorB.pageErrors).toEqual([]);

    telemetry.scenarios.blockedRollbackPastFloor = {
      passed: true,
      declaredRollbackFloor: "v2-bridge",
      attemptedRollbackTarget: "v1",
      expectedStaticRule: "api-path-removed-without-deprecation",
      tabBV2Client: {
        clientRelease: "v2-client",
        upstreamRelease: tabBPastFloorRes.headers()["x-conduit-upstream"],
        method: "GET",
        route: "/api/v2/tags",
        status: tabBPastFloorRes.status(),
        wirePayload: redactPayload(tabBPastFloorBody, [...RUNTIME_SECRETS]),
        decoderResult: tabBPastFloorDecode,
        uiRenderedFailure: (await tagListB.innerText()).trim(),
        reloaded: false,
        loadCount: collectorB.getLoadCount(),
      },
      tabAV1Contrast: {
        ...tabAPastFloor.summary,
        method: "GET",
        displayedTag: MIGRATION_TAGS.afterRollback,
        reloaded: false,
        loadCount: collectorA.getLoadCount(),
      },
    };
    flush(proxy);
  });
});
