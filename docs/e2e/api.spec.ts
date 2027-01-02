import { expect, test } from "@playwright/test";

for (const locale of ["", "ru/"]) {
  test(`${locale || "en/"} package API is generated, linked and source-backed`, async ({ page }) => {
    await page.goto(`/${locale}reference/stdlib/`);
    await page
      .locator("main a")
      .filter({ hasText: locale ? "Сгенерированный API пакета" : "Generated package API" })
      .click();
    await expect(page).toHaveURL(new RegExp(`/${locale}api/$`));
    await page.locator('main a[href="./string/"]').click();
    await expect(page).toHaveURL(new RegExp(`/${locale}api/string/$`));
    await expect(page.locator("main h1")).toHaveText("String");
    await expect(page.locator("main")).toContainText("length :");
    const source = page.locator('main a[href*="/packages/std/src/String.fl#L"]').first();
    await expect(source).toHaveAttribute(
      "href",
      /github\.com\/bondiano\/flick-lang\/blob\/[a-f0-9]{40}\/packages\/std\/src\/String\.fl#L\d+/,
    );
  });
}

test("API portal supports sidebar filtering, A-Z toggle, clickable signatures, and instances", async ({
  page,
}) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/api/prelude/");

  // Instances & Implementors are rendered on core types and classes.
  const optionItem = page.locator("article.api-item").filter({ has: page.locator("h3", { hasText: /^Option$/ }) });
  await expect(optionItem.locator("details.api-instances")).toBeVisible();
  const eqItem = page.locator("article.api-item").filter({ has: page.locator("h3", { hasText: /^Eq$/ }) });
  await expect(eqItem.locator("details.api-instances")).toBeVisible();

  // Sidebar A-Z toggle switches std between grouped and flat lists.
  const toggle = page.locator("#api-std-mode-toggle");
  await toggle.click();
  await expect(toggle).toHaveAttribute("aria-pressed", "true");
  await expect(page.locator('[data-std-view="flat"]')).toBeVisible();

  // Sidebar instant module filter narrows visible items.
  const filter = page.locator("#api-sidebar-filter");
  await filter.fill("hashmap");
  await expect(page.locator('#api-sidebar-nav [data-std-view="flat"] li[data-mod-name="hashmap"]')).toBeVisible();
  await expect(page.locator('#api-sidebar-nav [data-std-view="flat"] li[data-mod-name="string"]')).toBeHidden();

  // Clicking a type token in a signature navigates to its defining module.
  await page.goto("/api/string/");
  const listLink = page.locator(".api-sig-bar a.api-tok-ref").filter({ hasText: /^List$/ }).first();
  await expect(listLink).toBeVisible();
  await listLink.click();
  await expect(page).toHaveURL(/\/api\/prelude\/#/);
});

test("Flick API search finds symbols and Hoogle-style type signatures", async ({ page }) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/api/");

  await page.keyboard.press("/");
  const dialog = page.locator("#flick-api-search-dialog");
  await expect(dialog).toBeVisible();

  const input = page.locator("#flick-api-search-input");
  await input.fill("List.map");
  await expect(dialog.locator(".api-hit-name", { hasText: "List.map" }).first()).toBeVisible();

  await input.fill("(a -> b) -> List a -> List b");
  await expect(dialog.locator(".api-hit-list .api-hit-item").first()).toBeVisible();
  await expect(dialog.locator(".api-hit-name", { hasText: "List.map" }).first()).toBeVisible();
});

test("package overview pages and /api/llms.txt are served", async ({ page, request }) => {
  await page.goto("/api/packages/std/");
  await expect(page.locator("main h1")).toHaveText("std");
  await page.goto("/ru/api/packages/core/");
  await expect(page.locator("main h1")).toHaveText("core");

  const llms = await request.get("/api/llms.txt");
  expect(llms.status()).toBe(200);
  const body = await llms.text();
  expect(body).toContain("# Flick Package API");
  expect(body).toContain("String");
});
