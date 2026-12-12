// Playwright SPA interaction, immutable server lifecycle, and redacted
// telemetry helpers shared by `migration.spec.mjs` (#1632).
import { randomBytes } from "node:crypto";
import { mkdirSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";

import { expect } from "../client/node_modules/@playwright/test/index.mjs";
import { assertNoSecretLeak, redactHeaders, redactPayload, redactString } from "./common.mjs";
import { evaluateClientDecoder, parseJsonOrText } from "./decoder.mjs";
import { allocateEphemeralPort, startServer, stopServer } from "./runtime-env.mjs";
import { verifyManifest } from "./verify-manifest.mjs";

export const MIGRATION_TAGS = Object.freeze({
  initial: "initial-v1",
  afterUpgrade: "after-upgrade",
  afterRollback: "after-rollback",
});

export function releasePaths(manifest, artifactsDir, releaseId) {
  const rel = manifest.releases[releaseId];
  if (!rel) throw new Error(`Release "${releaseId}" not found in manifest`);
  return {
    release: rel,
    serverBin: join(artifactsDir, rel.serverBinary.path),
    clientDir: join(artifactsDir, rel.clientDir),
    openApiPath: join(artifactsDir, rel.openapi.path),
  };
}

export function makeEphemeralPassword(prefix, runtimeSecrets) {
  const value = `${prefix}-${randomBytes(8).toString("hex")}`;
  runtimeSecrets.add(value);
  return value;
}

export function flushTelemetry({ telemetry, telemetryOut, runtimeSecrets, proxy = null }) {
  if (proxy) {
    telemetry.proxyTransitions = proxy.getTransitions().map((t) => ({
      ...t,
      ...(t.staticDir ? { staticDir: undefined } : {}),
      ...(t.from?.staticDir ? { from: { staticRelease: t.from.staticRelease } } : {}),
      ...(t.to?.staticDir ? { to: { staticRelease: t.to.staticRelease } } : {}),
    }));
    telemetry.proxyApiTrace = proxy.getApiTrace();
  }
  const serialized = `${JSON.stringify(telemetry, null, 2)}\n`;
  assertNoSecretLeak(serialized, [...runtimeSecrets]);
  mkdirSync(dirname(telemetryOut), { recursive: true });
  writeFileSync(telemetryOut, serialized);
}

export function attachTabCollector({ page, tabName, clientRelease, openApiByRelease, runtimeSecrets, telemetry }) {
  const pageErrors = [];
  const pending = [];
  let loadCount = 0;

  page.on("domcontentloaded", () => {
    loadCount += 1;
  });

  page.on("pageerror", (err) => {
    const msg = redactString(err instanceof Error ? err.message : String(err), [...runtimeSecrets]);
    pageErrors.push(msg);
    telemetry.pageErrors.push({ tab: tabName, clientRelease, message: msg });
  });

  page.on("response", (response) => {
    const url = new URL(response.url());
    if (!url.pathname.startsWith("/api/")) return;
    const req = response.request();
    const task = (async () => {
      const status = response.status();
      const rawText = await response.text().catch(() => "");
      const parsedBody = parseJsonOrText(rawText);
      const parsedReqBody = parseJsonOrText(req.postData());
      if (parsedBody && typeof parsedBody === "object" && typeof parsedBody.user?.token === "string") {
        runtimeSecrets.add(parsedBody.user.token);
      }
      const secrets = [...runtimeSecrets];
      const decoderResult = evaluateClientDecoder(
        openApiByRelease[clientRelease],
        clientRelease,
        req.method(),
        url.pathname,
        status,
        parsedBody,
      );
      const entry = {
        tab: tabName,
        clientRelease,
        upstreamRelease: response.headers()["x-conduit-upstream"] ?? null,
        proxyGeneration: response.headers()["x-conduit-proxy-gen"] ?? null,
        method: req.method(),
        route: url.pathname,
        status,
        redactedRequestHeaders: redactHeaders(req.headers(), secrets),
        redactedRequestPayload: redactPayload(parsedReqBody, secrets),
        redactedWirePayload: redactPayload(parsedBody, secrets),
        decoderResult,
      };
      telemetry.exchanges.push(entry);
      return entry;
    })();
    pending.push(task);
  });

  return {
    pageErrors,
    getLoadCount: () => loadCount,
    async settle() {
      await Promise.allSettled(pending);
    },
  };
}

export async function seedInitialArticle(baseUrl, tag, runtimeSecrets) {
  const suffix = randomBytes(4).toString("hex");
  const password = makeEphemeralPassword("seed", runtimeSecrets);

  const regRes = await fetch(`${baseUrl}/api/users`, {
    method: "POST",
    headers: { "content-type": "application/json" },
    body: JSON.stringify({
      user: {
        username: `migseed${suffix}`,
        email: `migseed${suffix}@example.com`,
        password,
      },
    }),
  });
  if (regRes.status !== 201) {
    throw new Error(`Seed registration failed with HTTP ${regRes.status}: ${await regRes.text()}`);
  }
  const regJson = await regRes.json();
  const token = regJson?.user?.token;
  if (typeof token !== "string" || token.length === 0) {
    throw new Error("Seed registration returned no token");
  }
  runtimeSecrets.add(token);

  const artRes = await fetch(`${baseUrl}/api/articles`, {
    method: "POST",
    headers: {
      "content-type": "application/json",
      authorization: `Token ${token}`,
    },
    body: JSON.stringify({
      article: {
        title: `Migration Seed Article ${suffix}`,
        description: "Baseline article created on server-v1",
        body: "Seeded before live upgrade and rollback scenarios.",
        tagList: [tag],
      },
    }),
  });
  if (artRes.status !== 201) {
    throw new Error(`Seed article failed with HTTP ${artRes.status}: ${await artRes.text()}`);
  }
}

export async function launchVerifiedServer({
  releaseId,
  manifest,
  artifactsDir,
  databaseUrl,
  jwtSecret,
  activeServers,
}) {
  verifyManifest({ artifactsDir, releaseIds: [releaseId] });
  const paths = releasePaths(manifest, artifactsDir, releaseId);
  const port = await allocateEphemeralPort();
  const srv = await startServer({
    binaryPath: paths.serverBin,
    staticDir: paths.clientDir,
    databaseUrl,
    jwtSecret,
    port,
  });
  activeServers.add(srv.child);
  return srv;
}

export async function shutdownServer(srv, activeServers) {
  if (!srv) return;
  await stopServer(srv.child);
  activeServers.delete(srv.child);
}

/** Register a user via SPA navigation (zero full page reload). */
export async function registerViaSpa(page, userPrefix, expectedUpstream, runtimeSecrets) {
  const suffix = randomBytes(4).toString("hex");
  const username = `${userPrefix}${suffix}`;
  const email = `${username}@example.com`;
  const password = makeEphemeralPassword(userPrefix, runtimeSecrets);

  await page.click('nav a[href="/register"]');
  await expect(page).toHaveURL(/\/register$/);
  await page.fill('input[name="username"]', username);
  await page.fill('input[name="email"]', email);
  await page.fill('input[name="password"]', password);

  const regPromise = page.waitForResponse(
    (res) => res.request().method() === "POST" && new URL(res.url()).pathname === "/api/users",
  );
  await page.click('button[type="submit"]');
  const regRes = await regPromise;
  expect(regRes.status()).toBe(201);
  expect(regRes.headers()["x-conduit-upstream"]).toBe(expectedUpstream);

  const regBody = await regRes.json();
  if (typeof regBody?.user?.token === "string") {
    runtimeSecrets.add(regBody.user.token);
  }
  await expect(page).toHaveURL(/\/$/);
  await expect(page.locator(`nav a[href="/profile/${username}"]`)).toBeVisible();
  return username;
}

/**
 * Publish an article via SPA navigation (editor -> publish -> Home) so
 * `Atom.mutation ["articles"]` invalidates the tags query and triggers a live
 * `GET <expectedTagsPath>` without ever reloading the browser tab.
 */
export async function publishAndReturnHomeViaSpa(page, { title, tag, expectedUpstream, expectedTagsPath }) {
  await page.click('nav a[href="/editor"]');
  await expect(page).toHaveURL(/\/editor$/);
  await page.fill('input[name="title"]', title);
  await page.fill('input[name="description"]', `Published via live SPA on ${expectedUpstream}`);
  await page.fill('textarea[name="body"]', `Verifying ${expectedTagsPath} against ${expectedUpstream}.`);
  if (tag) {
    const tagInput = page.locator('input[name="tags"]');
    await tagInput.fill(tag);
    await tagInput.press("Enter");
    await expect(page.locator(".tag-list .tag-pill", { hasText: tag })).toBeVisible();
  }

  const createPromise = page.waitForResponse(
    (res) => res.request().method() === "POST" && new URL(res.url()).pathname === "/api/articles",
  );
  const tagsPromise = page.waitForResponse(
    (res) => res.request().method() === "GET" && new URL(res.url()).pathname === expectedTagsPath,
  );
  await page.click('button:has-text("Publish Article")');
  const createRes = await createPromise;
  expect(createRes.status()).toBe(201);
  expect(createRes.headers()["x-conduit-upstream"]).toBe(expectedUpstream);
  await expect(page).toHaveURL(/\/article\/.+/);

  await page.click("nav a.navbar-brand");
  await expect(page).toHaveURL(/\/$/);
  const tagsRes = await tagsPromise;
  return { createRes, tagsRes };
}

/**
 * Trigger a live `Atom.mutation ["articles"]` directly on the Home page by
 * toggling favorite on the first article preview, forcing `Home.tags` to
 * refetch `GET <expectedTagsPath>` in the already-open tab with zero reload.
 */
export async function refetchTagsOnHomeViaFavoriteMutation(page, { expectedUpstream, expectedTagsPath }) {
  const firstFavButton = page.locator(".article-preview button").first();
  await expect(firstFavButton).toBeVisible();

  const favPromise = page.waitForResponse(
    (res) =>
      (res.request().method() === "POST" || res.request().method() === "DELETE") &&
      /\/api\/articles\/[^/]+\/favorite$/.test(new URL(res.url()).pathname),
  );
  const tagsPromise = page.waitForResponse(
    (res) => res.request().method() === "GET" && new URL(res.url()).pathname === expectedTagsPath,
  );
  await firstFavButton.click();

  const favRes = await favPromise;
  expect(favRes.status()).toBe(200);
  expect(favRes.headers()["x-conduit-upstream"]).toBe(expectedUpstream);

  const tagsRes = await tagsPromise;
  return { favRes, tagsRes };
}

/**
 * Assert a live HTTP tags response came from `expectedUpstream`, carries
 * `expectedField` (and omits `forbiddenField`), contains every required tag,
 * and passes closed OpenAPI decoding for `clientRelease`.
 */
export async function assertTagsExchange({
  response,
  clientRelease,
  openApiByRelease,
  route,
  expectedUpstream,
  expectedField,
  forbiddenField,
  requiredTags,
  runtimeSecrets,
}) {
  expect(response.status()).toBe(200);
  expect(response.headers()["x-conduit-upstream"]).toBe(expectedUpstream);
  const wire = await response.json();
  for (const tag of requiredTags) {
    expect(wire[expectedField]).toContain(tag);
  }
  if (forbiddenField) {
    expect(forbiddenField in wire).toBe(false);
  }
  const decoderResult = evaluateClientDecoder(openApiByRelease[clientRelease], clientRelease, "GET", route, 200, wire);
  expect(decoderResult.ok).toBe(true);
  return {
    wire,
    decoderResult,
    summary: {
      clientRelease,
      upstreamRelease: response.headers()["x-conduit-upstream"],
      route,
      status: response.status(),
      wirePayload: redactPayload(wire, [...runtimeSecrets]),
      decoderResult,
    },
  };
}

/**
 * Verify on live immutable `v1` and `v2-breaking` servers that the breaking
 * rename fails in BOTH simple rollout orders and that dual-write `{ tags, items }`
 * fails closed `v1` decoding.
 */
export async function verifyBlockedDirectRollout({
  v1BaseUrl,
  breakingBaseUrl,
  openApiByRelease,
  seedTag,
  runtimeSecrets,
}) {
  // Direction 1 (server-first): old v1 client -> new v2-breaking server
  const v2Res = await fetch(`${breakingBaseUrl}/api/tags`);
  expect(v2Res.status).toBe(200);
  const v2Wire = await v2Res.json();
  expect(v2Wire.items).toContain(seedTag);
  const oldToNewDecode = evaluateClientDecoder(openApiByRelease.v1, "v1", "GET", "/api/tags", v2Res.status, v2Wire);
  expect(oldToNewDecode.ok).toBe(false);
  expect(oldToNewDecode.kind).toBe("decode_mismatch");
  expect(oldToNewDecode.issues.some((i) => i.includes("items: an unknown key"))).toBe(true);
  expect(oldToNewDecode.issues.some((i) => i.includes("tags: a missing key"))).toBe(true);

  // Direction 2 (client-first): new v2-breaking client -> old v1 server
  const v1Res = await fetch(`${v1BaseUrl}/api/tags`);
  expect(v1Res.status).toBe(200);
  const v1Wire = await v1Res.json();
  expect(v1Wire.tags).toContain(seedTag);
  const newToOldDecode = evaluateClientDecoder(
    openApiByRelease["v2-breaking"],
    "v2-breaking",
    "GET",
    "/api/tags",
    v1Res.status,
    v1Wire,
  );
  expect(newToOldDecode.ok).toBe(false);
  expect(newToOldDecode.kind).toBe("decode_mismatch");
  expect(newToOldDecode.issues.some((i) => i.includes("tags: an unknown key"))).toBe(true);
  expect(newToOldDecode.issues.some((i) => i.includes("items: a missing key"))).toBe(true);

  // Dual-write `{ tags, items }` still fails closed v1 decoding
  const dualWriteWire = { tags: v1Wire.tags, items: v2Wire.items };
  const dualWriteDecode = evaluateClientDecoder(openApiByRelease.v1, "v1", "GET", "/api/tags", 200, dualWriteWire);
  expect(dualWriteDecode.ok).toBe(false);
  expect(dualWriteDecode.kind).toBe("decode_mismatch");
  expect(dualWriteDecode.issues.some((i) => i.includes("items: an unknown key"))).toBe(true);

  const secrets = [...runtimeSecrets];
  return {
    passed: true,
    oldClientToNewServer: {
      pair: "(v1, v2-breaking)",
      method: "GET",
      route: "/api/tags",
      status: v2Res.status,
      wirePayload: redactPayload(v2Wire, secrets),
      decoderResult: oldToNewDecode,
    },
    newClientToOldServer: {
      pair: "(v2-breaking, v1)",
      method: "GET",
      route: "/api/tags",
      status: v1Res.status,
      wirePayload: redactPayload(v1Wire, secrets),
      decoderResult: newToOldDecode,
    },
    dualWriteClosedV1: {
      client: "v1",
      method: "GET",
      route: "/api/tags",
      status: 200,
      wirePayload: redactPayload(dualWriteWire, secrets),
      decoderResult: dualWriteDecode,
    },
  };
}
