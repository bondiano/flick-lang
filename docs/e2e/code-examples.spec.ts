import { expect, test } from "@playwright/test";

test("documentation examples switch between Flick, JS, and Go, copy active code, and open in Playground", async ({
  context,
  page,
}) => {
  await context.grantPermissions(["clipboard-read", "clipboard-write"]);
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/start/why/");

  const example = page
    .locator(".flick-code-example")
    .filter({ has: page.locator('[data-panel="go"]') })
    .first();
  await example.scrollIntoViewIfNeeded();

  const flickTab = example.getByRole("tab", { name: "Flick", exact: true });
  const jsTab = example.getByRole("tab", { name: "JS", exact: true });
  const goTab = example.getByRole("tab", { name: "Go", exact: true });
  await expect(flickTab).toHaveAttribute("aria-selected", "true");
  await expect(jsTab).toHaveAttribute("aria-selected", "false");
  await expect(goTab).toHaveAttribute("aria-selected", "false");
  await expect(example.getByRole("tab", { name: /lua/i })).toHaveCount(0);

  const flickPanel = example.locator('[data-panel="flick"]');
  const jsPanel = example.locator('[data-panel="js"]');
  const goPanel = example.locator('[data-panel="go"]');
  await expect(flickPanel).toBeVisible();
  await expect(jsPanel).toBeHidden();
  await expect(goPanel).toBeHidden();

  // Copy Flick code on the initial tab.
  const copyButton = example.locator(".flick-code-actions button").last();
  await copyButton.click();
  const copiedFlick = await page.evaluate(() => navigator.clipboard.readText());
  expect(copiedFlick.trim().length).toBeGreaterThan(0);

  // Switch to JS and verify panel visibility + clipboard copy.
  await jsTab.click();
  await expect(jsTab).toHaveAttribute("aria-selected", "true");
  await expect(flickPanel).toBeHidden();
  await expect(jsPanel).toBeVisible();
  await copyButton.click();
  const copiedJs = await page.evaluate(() => navigator.clipboard.readText());
  expect(copiedJs).not.toBe(copiedFlick);
  expect(copiedJs).toMatch(/\b(export|const|function|let)\b/);

  // Switch to Go and verify panel visibility + clipboard copy.
  await goTab.click();
  await expect(goTab).toHaveAttribute("aria-selected", "true");
  await expect(jsPanel).toBeHidden();
  await expect(goPanel).toBeVisible();
  await copyButton.click();
  const copiedGo = await page.evaluate(() => navigator.clipboard.readText());
  expect(copiedGo).toContain("package main");
  expect(copiedGo).not.toContain("//line ");

  // Open in Playground opens /play/#code=... in a new tab and loads cleanly.
  const playgroundButton = example.getByRole("button", { name: "Open in Playground" });
  await expect(playgroundButton).toBeVisible();
  const [playPage] = await Promise.all([
    context.waitForEvent("page"),
    playgroundButton.click(),
  ]);
  await playPage.waitForLoadState("domcontentloaded");
  expect(playPage.url()).toContain("/play/#code=");
  await expect(playPage.locator(".cm-content")).toContainText("module Main", { timeout: 60_000 });
  await playPage.close();
});

test("Russian docs localize example controls and narrow viewports do not overflow", async ({
  context,
  page,
}) => {
  await page.setViewportSize({ width: 390, height: 844 });
  await page.goto("/ru/start/why/");

  const example = page.locator(".flick-code-example").first();
  await example.scrollIntoViewIfNeeded();
  await expect(example.getByRole("button", { name: "Копировать код" })).toBeVisible();

  const playButton = example.getByRole("button", { name: "Открыть в песочнице" });
  await expect(playButton).toBeVisible();
  expect(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)).toBe(true);

  const [playPage] = await Promise.all([
    context.waitForEvent("page"),
    playButton.click(),
  ]);
  await playPage.waitForLoadState("domcontentloaded");
  expect(playPage.url()).toContain("/ru/play/#code=");
  await playPage.close();
});

test("API signatures render clickable tokens with copy controls and no broken tabs", async ({
  context,
  page,
}) => {
  await context.grantPermissions(["clipboard-read", "clipboard-write"]);
  await page.goto("/api/list/");
  const valueItem = page.locator("#values ~ .api-items .api-item").first();
  const sigBar = valueItem.locator(".api-sig-bar");
  await expect(sigBar).toBeVisible();
  await expect(sigBar.locator(".flick-code-tabs")).toHaveCount(0);
  const copyBtn = sigBar.locator(".api-sig-copy");
  await expect(copyBtn).toBeVisible();
  await copyBtn.click();
  const copied = await page.evaluate(() => navigator.clipboard.readText());
  expect(copied).toContain(" : ");
});
