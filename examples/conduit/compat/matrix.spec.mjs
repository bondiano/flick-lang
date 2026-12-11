// Real Chromium Playwright suite exercising one prebuilt (client, server) pair
// across all three user-observable boundaries required by #1631:
//   1. GET /api/tags (seeded tag vs expected closed-decoder failure on rename)
//   2. Request with a body (POST /api/users + POST /api/articles via browser forms)
//   3. Typed errors (POST /api/users/login -> 401 Unauthorized, POST /api/users -> 422 Unprocessable)
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { dirname } from "node:path";
import process from "node:process";

import { expect, test } from "../client/node_modules/@playwright/test/index.mjs";
import {
  assertNoSecretLeak,
  redactHeaders,
  redactPayload,
  redactString,
  SCENARIO_INPUTS,
} from "./common.mjs";
import { evaluateClientDecoder, parseJsonOrText } from "./decoder.mjs";

if (!process.env.COMPAT_PAIR_JSON || !process.env.COMPAT_BASE_URL || !process.env.COMPAT_TELEMETRY_OUT) {
  throw new Error(
    "matrix.spec.mjs must be launched by run-matrix.mjs with COMPAT_PAIR_JSON, COMPAT_BASE_URL, and COMPAT_TELEMETRY_OUT",
  );
}

const PAIR = JSON.parse(process.env.COMPAT_PAIR_JSON);
const BASE_URL = process.env.COMPAT_BASE_URL;
const TELEMETRY_OUT = process.env.COMPAT_TELEMETRY_OUT;
const RUNTIME_SECRETS = new Set(
  [process.env.COMPAT_JWT_SECRET].filter((s) => typeof s === "string" && s.length >= 4),
);
const CLIENT_OPENAPI = JSON.parse(readFileSync(PAIR.clientOpenApiPath, "utf8"));

const pairTelemetry = {
  pair: {
    id: PAIR.id,
    label: PAIR.label,
    client: PAIR.client,
    server: PAIR.server,
    kind: PAIR.kind,
    expectTagsOk: PAIR.expectTagsOk,
  },
  boundaries: [],
  exchanges: [],
  pageErrors: [],
};

const decodeForClient = (method, pathname, status, body) =>
  evaluateClientDecoder(CLIENT_OPENAPI, PAIR.client, method, pathname, status, body);

function flushTelemetry() {
  const secrets = [...RUNTIME_SECRETS];
  const serialized = `${JSON.stringify(pairTelemetry, null, 2)}\n`;
  assertNoSecretLeak(serialized, secrets);
  mkdirSync(dirname(TELEMETRY_OUT), { recursive: true });
  writeFileSync(TELEMETRY_OUT, serialized);
}

/** Attach network and runtime-error telemetry capture to a Playwright page. */
function attachTelemetry(page) {
  const pageErrors = [];
  const pending = [];

  page.on("pageerror", (err) => {
    const secrets = [...RUNTIME_SECRETS];
    const msg = redactString(err instanceof Error ? err.message : String(err), secrets);
    pageErrors.push(msg);
    pairTelemetry.pageErrors.push(msg);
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
        RUNTIME_SECRETS.add(parsedBody.user.token);
      }
      const secrets = [...RUNTIME_SECRETS];
      const decoderResult = decodeForClient(req.method(), url.pathname, status, parsedBody);
      const entry = {
        pair: PAIR.label,
        method: req.method(),
        route: url.pathname,
        status,
        redactedRequestHeaders: redactHeaders(req.headers(), secrets),
        redactedRequestPayload: redactPayload(parsedReqBody, secrets),
        redactedWirePayload: redactPayload(parsedBody, secrets),
        decoderResult,
      };
      pairTelemetry.exchanges.push(entry);
      return entry;
    })();
    pending.push(task);
  });

  return {
    pageErrors,
    async settle() {
      await Promise.allSettled(pending);
    },
  };
}

/** Seed one article carrying `compat-tag` via the running pair's real HTTP API. */
async function seedArticleWithTag(tag) {
  const suffix = `${Date.now()}${Math.floor(Math.random() * 1000)}`;
  const seedPassword = `SeedPass!${suffix}`;
  RUNTIME_SECRETS.add(seedPassword);

  const regRes = await fetch(`${BASE_URL}/api/users`, {
    method: "POST",
    headers: { "content-type": "application/json" },
    body: JSON.stringify({
      user: {
        username: `seeder${suffix}`,
        email: `seeder${suffix}@example.com`,
        password: seedPassword,
      },
    }),
  });
  if (regRes.status !== 201) {
    throw new Error(`Seed registration failed with HTTP ${regRes.status}: ${await regRes.text()}`);
  }
  const regJson = await regRes.json();
  const token = regJson?.user?.token;
  if (typeof token !== "string" || token.length === 0) {
    throw new Error("Seed registration returned no JWT token");
  }
  RUNTIME_SECRETS.add(token);

  const artRes = await fetch(`${BASE_URL}/api/articles`, {
    method: "POST",
    headers: {
      "content-type": "application/json",
      authorization: `Token ${token}`,
    },
    body: JSON.stringify({
      article: {
        title: `Seeded Compatibility Article ${suffix}`,
        description: "Seeds a tag for GET /api/tags matrix verification",
        body: "Seed body content for compatibility matrix.",
        tagList: [tag],
      },
    }),
  });
  if (artRes.status !== 201) {
    throw new Error(`Seed article creation failed with HTTP ${artRes.status}: ${await artRes.text()}`);
  }
}

test.describe.serial(`Conduit compat matrix ${PAIR.label}`, () => {
  test.beforeAll(async () => {
    await seedArticleWithTag(SCENARIO_INPUTS.seedTag);
  });

  test.afterAll(() => {
    flushTelemetry();
  });

  test("1. GET /api/tags boundary", async ({ page }) => {
    const collector = attachTelemetry(page);
    const tagsResponsePromise = page.waitForResponse(
      (res) => res.request().method() === "GET" && new URL(res.url()).pathname === "/api/tags",
    );

    await page.goto("/", { waitUntil: "domcontentloaded" });
    const tagsResponse = await tagsResponsePromise;
    expect(tagsResponse.status()).toBe(200);

    const wirePayload = await tagsResponse.json();
    const decoderResult = decodeForClient("GET", "/api/tags", tagsResponse.status(), wirePayload);
    const tagList = page.locator(".sidebar .tag-list");
    await expect(tagList).toBeVisible();
    await expect(tagList).not.toContainText("Loading tags...", { timeout: 10_000 });

    let uiResult;
    if (PAIR.expectTagsOk) {
      await expect(tagList.locator(".tag-pill", { hasText: SCENARIO_INPUTS.seedTag })).toBeVisible();
      await expect(tagList).not.toContainText("The tags cannot be loaded.");
      expect(decoderResult.ok, `expected GET /api/tags decoder ok: ${JSON.stringify(decoderResult)}`).toBe(true);
      expect(wirePayload).toBeTruthy();
      uiResult = {
        ok: true,
        displayedTag: SCENARIO_INPUTS.seedTag,
        sidebarText: (await tagList.innerText()).trim(),
      };
    } else {
      await expect(tagList).toContainText("The tags cannot be loaded.");
      await expect(tagList.locator(".tag-pill", { hasText: SCENARIO_INPUTS.seedTag })).toHaveCount(0);
      expect(decoderResult.ok, "expected closed client decoder mismatch on renamed TagsBody").toBe(false);
      expect(decoderResult.kind).toBe("decode_mismatch");
      expect(decoderResult.issues.some((i) => i.includes("unknown key"))).toBe(true);
      expect(decoderResult.issues.some((i) => i.includes("missing key"))).toBe(true);
      const expectedServerField = PAIR.server === "v2-breaking" ? "items" : "tags";
      expect(wirePayload[expectedServerField]).toContain(SCENARIO_INPUTS.seedTag);
      uiResult = {
        ok: false,
        expectedFailureRendered: true,
        sidebarText: (await tagList.innerText()).trim(),
      };
    }

    await collector.settle();
    expect(collector.pageErrors, `unexpected page errors: ${collector.pageErrors.join("; ")}`).toEqual([]);

    pairTelemetry.boundaries.push({
      pair: PAIR.label,
      boundary: "get_tags",
      method: "GET",
      route: "/api/tags",
      status: tagsResponse.status(),
      redactedWirePayload: redactPayload(wirePayload, [...RUNTIME_SECRETS]),
      decoderResult,
      uiResult,
    });
    flushTelemetry();
  });

  test("2. Request with body: register user and create article via real browser forms", async ({ page }) => {
    const collector = attachTelemetry(page);
    const suffix = `${Date.now()}${Math.floor(Math.random() * 1000)}`;
    const username = `${SCENARIO_INPUTS.userPrefix}${suffix}`;
    const email = `${username}@example.com`;
    const password = `CompatPass!${suffix}`;
    RUNTIME_SECRETS.add(password);

    // Register user via /register form (POST /api/users)
    await page.goto("/register", { waitUntil: "domcontentloaded" });
    await page.fill('input[name="username"]', username);
    await page.fill('input[name="email"]', email);
    await page.fill('input[name="password"]', password);

    const registerResponsePromise = page.waitForResponse(
      (res) => res.request().method() === "POST" && new URL(res.url()).pathname === "/api/users",
    );
    await page.click('button[type="submit"]');
    const registerResponse = await registerResponsePromise;
    expect(registerResponse.status()).toBe(201);

    const registerWire = await registerResponse.json();
    if (typeof registerWire?.user?.token === "string") {
      RUNTIME_SECRETS.add(registerWire.user.token);
    }
    const registerDecoder = decodeForClient("POST", "/api/users", registerResponse.status(), registerWire);
    expect(registerDecoder.ok).toBe(true);

    await expect(page).toHaveURL(/\/$/);
    await expect(page.locator(`nav a[href="/profile/${username}"]`)).toBeVisible();

    pairTelemetry.boundaries.push({
      pair: PAIR.label,
      boundary: "request_body_register",
      method: "POST",
      route: "/api/users",
      status: registerResponse.status(),
      redactedRequestPayload: redactPayload(
        parseJsonOrText(registerResponse.request().postData()),
        [...RUNTIME_SECRETS],
      ),
      redactedWirePayload: redactPayload(registerWire, [...RUNTIME_SECRETS]),
      decoderResult: registerDecoder,
      uiResult: {
        ok: true,
        navigatedTo: new URL(page.url()).pathname,
        signedInUsername: username,
      },
    });

    // Create article via /editor form (POST /api/articles)
    const title = `${SCENARIO_INPUTS.articleTitlePrefix} ${suffix}`;
    const description = `Created through real browser forms on ${PAIR.label}`;
    const body = `Body payload verified across ${PAIR.label}.`;

    await page.click('a[href="/editor"]');
    await expect(page).toHaveURL(/\/editor$/);
    await page.fill('input[name="title"]', title);
    await page.fill('input[name="description"]', description);
    await page.fill('textarea[name="body"]', body);
    const tagInput = page.locator('input[name="tags"]');
    await tagInput.fill(SCENARIO_INPUTS.browserArticleTag);
    await tagInput.press("Enter");
    await expect(page.locator(".tag-list .tag-pill", { hasText: SCENARIO_INPUTS.browserArticleTag })).toBeVisible();

    const createArticleResponsePromise = page.waitForResponse(
      (res) => res.request().method() === "POST" && new URL(res.url()).pathname === "/api/articles",
    );
    await page.click('button:has-text("Publish Article")');
    const articleResponse = await createArticleResponsePromise;
    expect(articleResponse.status()).toBe(201);

    const articleWire = await articleResponse.json();
    const articleDecoder = decodeForClient("POST", "/api/articles", articleResponse.status(), articleWire);
    expect(articleDecoder.ok).toBe(true);

    await expect(page).toHaveURL(/\/article\/.+/);
    await expect(page.locator(".article-page h1")).toHaveText(title);
    await expect(page.locator(".article-content")).toContainText(body);
    await expect(page.locator(".tag-list .tag-default", { hasText: SCENARIO_INPUTS.browserArticleTag })).toBeVisible();

    await collector.settle();
    expect(collector.pageErrors, `unexpected page errors: ${collector.pageErrors.join("; ")}`).toEqual([]);

    pairTelemetry.boundaries.push({
      pair: PAIR.label,
      boundary: "request_body_create_article",
      method: "POST",
      route: "/api/articles",
      status: articleResponse.status(),
      redactedRequestPayload: redactPayload(
        parseJsonOrText(articleResponse.request().postData()),
        [...RUNTIME_SECRETS],
      ),
      redactedWirePayload: redactPayload(articleWire, [...RUNTIME_SECRETS]),
      decoderResult: articleDecoder,
      uiResult: {
        ok: true,
        navigatedTo: new URL(page.url()).pathname,
        renderedTitle: (await page.locator(".article-page h1").innerText()).trim(),
        renderedTag: SCENARIO_INPUTS.browserArticleTag,
      },
    });
    flushTelemetry();
  });

  test("3a. Typed error: invalid login returns 401 Unauthorized rendering credentials invalid", async ({ page }) => {
    const collector = attachTelemetry(page);
    const badPassword = "WrongCompatPassword!123";
    RUNTIME_SECRETS.add(badPassword);

    await page.goto("/login", { waitUntil: "domcontentloaded" });
    await page.fill('input[name="email"]', SCENARIO_INPUTS.invalidLoginEmail);
    await page.fill('input[name="password"]', badPassword);

    const loginResponsePromise = page.waitForResponse(
      (res) => res.request().method() === "POST" && new URL(res.url()).pathname === "/api/users/login",
    );
    await page.click('button[type="submit"]');
    const loginResponse = await loginResponsePromise;
    expect(loginResponse.status()).toBe(401);

    const loginWire = await loginResponse.json();
    const loginDecoder = decodeForClient("POST", "/api/users/login", loginResponse.status(), loginWire);
    expect(loginDecoder.ok).toBe(true);
    expect(loginDecoder.kind).toBe("decoded_typed_error");

    const errorList = page.locator(".error-messages");
    await expect(errorList).toBeVisible();
    await expect(errorList).toContainText("credentials invalid");
    await expect(page).toHaveURL(/\/login$/);

    await collector.settle();
    expect(collector.pageErrors, `unexpected page errors: ${collector.pageErrors.join("; ")}`).toEqual([]);

    pairTelemetry.boundaries.push({
      pair: PAIR.label,
      boundary: "typed_error_unauthorized_login",
      method: "POST",
      route: "/api/users/login",
      status: loginResponse.status(),
      redactedRequestPayload: redactPayload(
        parseJsonOrText(loginResponse.request().postData()),
        [...RUNTIME_SECRETS],
      ),
      redactedWirePayload: redactPayload(loginWire, [...RUNTIME_SECRETS]),
      decoderResult: loginDecoder,
      uiResult: {
        ok: true,
        errorText: (await errorList.innerText()).trim(),
      },
    });
    flushTelemetry();
  });

  test("3b. Typed error: blank registration returns 422 Unprocessable rendering can't be blank", async ({ page }) => {
    const collector = attachTelemetry(page);

    await page.goto("/register", { waitUntil: "domcontentloaded" });
    await expect(page.locator('input[name="username"]')).toHaveValue("");
    await expect(page.locator('input[name="email"]')).toHaveValue("");
    await expect(page.locator('input[name="password"]')).toHaveValue("");

    const blankRegPromise = page.waitForResponse(
      (res) => res.request().method() === "POST" && new URL(res.url()).pathname === "/api/users",
    );
    await page.click('button[type="submit"]');
    const blankRegResponse = await blankRegPromise;
    expect(blankRegResponse.status()).toBe(422);

    const blankRegWire = await blankRegResponse.json();
    const blankRegDecoder = decodeForClient("POST", "/api/users", blankRegResponse.status(), blankRegWire);
    expect(blankRegDecoder.ok).toBe(true);
    expect(blankRegDecoder.kind).toBe("decoded_typed_error");

    const errorList = page.locator(".error-messages");
    await expect(errorList).toBeVisible();
    await expect(errorList).toContainText("can't be blank");
    await expect(page).toHaveURL(/\/register$/);

    await collector.settle();
    expect(collector.pageErrors, `unexpected page errors: ${collector.pageErrors.join("; ")}`).toEqual([]);

    pairTelemetry.boundaries.push({
      pair: PAIR.label,
      boundary: "typed_error_unprocessable_register",
      method: "POST",
      route: "/api/users",
      status: blankRegResponse.status(),
      redactedRequestPayload: redactPayload(
        parseJsonOrText(blankRegResponse.request().postData()),
        [...RUNTIME_SECRETS],
      ),
      redactedWirePayload: redactPayload(blankRegWire, [...RUNTIME_SECRETS]),
      decoderResult: blankRegDecoder,
      uiResult: {
        ok: true,
        errorText: (await errorList.innerText()).trim(),
      },
    });
    flushTelemetry();
  });
});
