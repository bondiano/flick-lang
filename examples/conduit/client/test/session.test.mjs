// Run after the client build with node --test test/session.test.mjs.
// Same-origin tabs use real storage events. Only the API responses are mocked.
import assert from "node:assert/strict";
import { join } from "node:path";
import { test } from "node:test";
import { chromium } from "@playwright/test";

const dist = join(import.meta.dirname, "../dist");
const origin = "http://conduit.test";

test("session changes across tabs and retry after a transient restoration failure", async t => {
  const browser = await chromium.launch({ executablePath: process.env.CHROMIUM });
  t.after(() => browser.close());
  const context = await browser.newContext({ baseURL: origin });
  let offline = false;
  const user = { email: "ada@example.com", username: "ada", token: "session-a", image: null, bio: null };
  await context.route("**/*", route => {
    const url = new URL(route.request().url());
    if (url.origin !== origin) return route.abort();
    switch (url.pathname) {
      case "/api/users/login": return route.fulfill({ json: { user } });
      case "/api/user":
        if (offline) return route.fulfill({ status: 500, body: "unavailable" });
        return route.fulfill({ json: { user } });
      case "/api/tags": return route.fulfill({ json: { tags: [] } });
      case "/api/articles": return route.fulfill({ json: { articles: [], articlesCount: 0 } });
      default:
        if (url.pathname.startsWith("/api/")) return route.fulfill({ status: 404 });
        return route.fulfill({ path: join(dist, url.pathname.startsWith("/assets/") ? url.pathname : "index.html") });
    }
  });

  const login = await context.newPage();
  const other = await context.newPage();
  await Promise.all([login.goto("/login"), other.goto("/")]);
  await login.evaluate(() => { window.initialTab = true; });
  await login.fill('[name="email"]', user.email);
  await login.fill('[name="password"]', "password");
  await login.click('button[type="submit"]');
  await other.locator('nav a[href="/profile/ada"]').waitFor();
  await login.locator('nav a[href="/profile/ada"]').waitFor();
  assert.equal(await login.evaluate(() => window.initialTab), true);

  for (const path of ["/settings", "/editor/example"]) {
    offline = true;
    await other.goto(path);
    await other.locator(".error-messages").waitFor();
    assert.equal(await other.locator("form").count(), 0);
    assert.equal(await other.evaluate(() => localStorage.getItem("jwtToken")), user.token);
  }
  await other.goto("/settings");
  await other.getByText("Try again").waitFor();
  offline = false;
  await other.getByText("Try again").click();
  await other.locator('[name="username"]').waitFor();
  assert.equal(await other.inputValue('[name="username"]'), "ada");

  // Wait for delivery in the other document, including a queued storage event.
  await other.evaluate(() => {
    window.observed = false;
    window.addEventListener("storage", () => { window.observed = true; }, { once: true });
  });
  await login.evaluate(() => localStorage.setItem("theme", "dark"));
  await other.waitForFunction(() => window.observed);
  await login.evaluate(() => localStorage.clear());
  await other.waitForURL("**/login");
  await other.locator('input[name="password"]').waitFor();
  assert.equal(await other.locator(".settings-page").count(), 0);
});
