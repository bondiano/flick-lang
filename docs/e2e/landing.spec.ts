import { expect, test } from "@playwright/test";
import { hoverWord, ready, wordAt } from "./helpers.ts";

// The compiler loads on the first hover, so the first answer may wait for it.
const LOADING = { timeout: 60_000 };

test("the homepage serves its styles and wordmark from the site root", async ({ page }) => {
  const homepage = await page.goto("/");
  expect(homepage?.status()).toBe(200);
  expect(new URL(page.url()).pathname).toBe("/");

  const stylesheets = await page.locator('link[rel="stylesheet"]').evaluateAll(links =>
    links.map(link => ({ path: link.getAttribute("href"), loaded: link instanceof HTMLLinkElement && link.sheet !== null })));
  expect(stylesheets.length).toBeGreaterThan(0);
  for (const { path, loaded } of stylesheets) {
    expect(path).toMatch(/^\/_astro\//);
    expect(loaded, path ?? "missing stylesheet URL").toBe(true);
  }

  const wordmark = page.locator(".site-header .brand-light");
  await expect(wordmark).toHaveAttribute("src", "/flick-wordmark.svg");
  await expect.poll(() => wordmark.evaluate(image => image instanceof HTMLImageElement && image.naturalWidth > 0)).toBe(true);
});

for (const locale of ["", "ru/"]) {
  test(`the map clears the train and continues into the route when stacked (${locale || "en/"})`, async ({ page }) => {
    await page.goto(`/${locale}`);
    await page.evaluate(() => document.fonts.ready);
    await expect(page.locator(".hero")).not.toContainText(/In alpha|Альфа\./);
    const bottom = (selector: string) => page.locator(selector).evaluate(el => el.getBoundingClientRect().bottom);

    for (const [width, height] of [[1280, 720], [1440, 900], [1710, 1068], [1920, 1080], [2560, 1080]]) {
      await page.setViewportSize({ width, height });
      await expect(page.locator(".map-unit")).toBeVisible();
      expect.soft(await bottom(".map-unit")).toBeLessThan(await bottom(".hero-demo"));
      expect.soft(Math.round(await bottom(".hero-landscape")), `${width} × ${height}`).toBe(height);
    }

    await page.setViewportSize({ width: 768, height: 1024 });
    expect(await bottom(".map-exit")).toBeCloseTo(await bottom(".hero"), 0);
  });

  test(`the footer follows the header margins (${locale || "en/"})`, async ({ page }) => {
    await page.goto(`/${locale}`);
    const brandLeft = (selector: string) => page.locator(selector).evaluate(el => el.getBoundingClientRect().left);
    for (const width of [390, 1440, 2560]) {
      await page.setViewportSize({ width, height: 900 });
      expect(await brandLeft(".home-footer .flick-brand")).toBeCloseTo(await brandLeft(".site-header .flick-brand"), 0);
    }
  });

  test(`the new targets and ticket example are reachable from the homepage (${locale || "en/"})`, async ({ page, context }) => {
    if (locale) await page.setViewportSize({ width: 390, height: 844 });
    await page.goto(`/${locale}`);
    const hero = page.locator(".hero");
    for (const [label, target] of [["WebAssembly", "wasm"], ["Flick VM", "vm"]]) {
      await hero.getByRole("link", { name: label, exact: true }).click();
      await expect(page.locator(`#${target}-title:target`)).toBeInViewport();
    }

    const example = page.locator(".tickets");
    const open = example.getByRole("button", { name: locale ? "Открыть в песочнице" : "Open in Playground" });
    const [play] = await Promise.all([context.waitForEvent("page"), open.click()]);
    await play.waitForURL(`/${locale}play/#code=*`);
    await expect(page).toHaveURL(`/${locale}#vm-title`);
    expect(await play.evaluate(() => window.opener === null)).toBe(true);
    await ready(play);
    await expect(play.locator(".cm-content")).toContainText("List.map .fare");
    await expect(play.locator(".fp-output")).toHaveCount(0);
    await play.getByRole("button", { name: locale ? "Запустить" : "Run", exact: true }).click();
    await expect(play.locator(".fp-output")).toHaveText("18", LOADING);
  });

  test(`a Flick panel of the landing page shows what the compiler knows (${locale || "en/"})`, async ({ page }) => {
    await page.goto(`/${locale}`);
    const tip = page.locator("#flick-code-hover");
    await expect(page.locator(".hover-hint")).toBeVisible();
    await page.locator(".read-code").scrollIntoViewIfNeeded();
    await hoverWord(page, "let load_view id", "load_view", ".read-code .line");
    await expect(tip).toContainText("load_view : UserId ->{Users, Log; NotFound} UserView", LOADING);
    await page.keyboard.press("Escape");
    await expect(tip).toBeHidden();

    // a name inside a plugin's block: the block's own documentation of the field
    await page.locator(".code-panel[data-sample=plugins]").scrollIntoViewIfNeeded();
    await hoverWord(page, "flag loud", "loud", ".code-panel[data-sample=plugins] .line");
    await expect(tip).toContainText("Print in capitals");
    await page.mouse.move(1, 1);
    await expect(tip).toBeHidden();
  });
}

test.describe("on a phone", () => {
  test.use({ viewport: { width: 390, height: 844 }, hasTouch: true, isMobile: true });

  test("the landing page fits, and a tap asks the compiler", async ({ page }) => {
    await page.goto("/");
    expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBeLessThanOrEqual(390);
    await page.locator(".read-code").scrollIntoViewIfNeeded();
    const word = await wordAt(page, "let load_view id", "load_view", ".read-code .line");
    await page.touchscreen.tap(word.x, word.y);
    const tip = page.locator("#flick-code-hover");
    await expect(tip).toContainText("load_view : UserId", LOADING);
    await page.locator("#read-title").tap();
    await expect(tip).toBeHidden();
  });
});
