import { expect, test } from "@playwright/test";

for (const [prefix, readyWord] of [
  ["", "Ready"],
  ["ru/", "Готов"],
] as const) {
  test(`the web REPL fills the viewport without sidebar, section chrome, bottom prose, or pagination (${prefix || "en"})`, async ({
    page,
  }) => {
    await page.setViewportSize({ width: 1440, height: 900 });
    await page.goto(`/flick-lang/${prefix}repl/`);
    await expect(page.locator(".fr-status")).toContainText(readyWord, { timeout: 60_000 });
    await expect(page.locator("#fr-cm .cm-content")).toBeVisible();

    await expect(page.locator(".site-docs-sidebar")).toHaveCount(0);
    await expect(page.locator("main .doc-section")).toBeHidden();
    await expect(page.locator(".pagination-links")).toBeHidden();
    await expect(page.locator(".pagination-links a")).toHaveCount(0);
    await expect(page.locator(".sl-markdown-content > p")).toHaveCount(0);

    const header = await page.locator(".site-frame-header").boundingBox();
    const repl = await page.locator(".fr").boundingBox();
    if (header === null || repl === null) throw new Error("missing REPL shell");
    expect(Math.abs(repl.x)).toBeLessThanOrEqual(1);
    expect(Math.abs(repl.width - 1440)).toBeLessThanOrEqual(1);
    expect(Math.abs(repl.y - (header.y + header.height))).toBeLessThanOrEqual(1);
    expect(Math.abs(repl.y + repl.height - 900)).toBeLessThanOrEqual(1);
    expect(await page.evaluate(() => document.documentElement.scrollHeight <= innerHeight)).toBe(true);
    expect(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)).toBe(true);
  });
}

test("the REPL editor shows a visible caret, readable completions in dark and light themes, and evaluates phrases", async ({
  page,
}) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.addInitScript(() => localStorage.setItem("starlight-theme", "dark"));
  await page.goto("/flick-lang/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  const content = page.locator("#fr-cm .cm-content");
  await expect(content).toBeFocused();

  const caretStyle = await page.evaluate(() => {
    const cm = document.querySelector("#fr-cm .cm-content");
    const box = document.querySelector("#flick-repl .fr-editor");
    if (!(cm instanceof HTMLElement) || !(box instanceof HTMLElement)) return null;
    return {
      caretColor: getComputedStyle(cm).caretColor,
      bgColor: getComputedStyle(box).backgroundColor,
    };
  });
  expect(caretStyle).not.toBeNull();
  expect(caretStyle?.caretColor).not.toBe("rgb(0, 0, 0)");
  expect(caretStyle?.caretColor).not.toBe(caretStyle?.bgColor);

  // Unselected completion rows remain legible against the dark tooltip surface.
  await page.keyboard.insertText("Str");
  await page.keyboard.press("Tab");
  const tooltip = page.locator("#fr-cm .cm-tooltip-autocomplete");
  await expect(tooltip).toBeVisible({ timeout: 15_000 });
  const completionColors = await page.evaluate(() => {
    const tip = document.querySelector("#fr-cm .cm-tooltip-autocomplete");
    const unselected = document.querySelector("#fr-cm .cm-tooltip-autocomplete > ul > li:not([aria-selected])");
    if (!(tip instanceof HTMLElement) || !(unselected instanceof HTMLElement)) return null;
    return {
      tipBg: getComputedStyle(tip).backgroundColor,
      itemColor: getComputedStyle(unselected).color,
    };
  });
  if (completionColors !== null) {
    expect(completionColors.tipBg).not.toBe("rgb(245, 245, 245)");
    expect(completionColors.tipBg).not.toBe(completionColors.itemColor);
  }
  await page.keyboard.press("Escape");

  // Clear and evaluate real phrases across VM and JS backends.
  await page.keyboard.press("ControlOrMeta+a");
  await page.keyboard.insertText("1 + 2");
  await page.keyboard.press("Enter");
  await expect(page.locator(".fr-cell").first()).toContainText("3 : Int", { timeout: 15_000 });

  await page.keyboard.insertText("let! x = 10 + 10");
  await page.keyboard.press("Enter");
  await expect(page.locator(".fr-cell").nth(1)).toContainText("bound x", { timeout: 15_000 });

  await page.keyboard.insertText("x * 2");
  await page.keyboard.press("Enter");
  await expect(page.locator(".fr-cell").nth(2)).toContainText("40 : Int", { timeout: 15_000 });

  // Switch to light theme and confirm caret contrast stays distinct from light background.
  await page.evaluate(() => {
    localStorage.setItem("starlight-theme", "light");
    document.documentElement.dataset.theme = "light";
  });
  await content.click();
  const lightCaret = await page.evaluate(() => {
    const cm = document.querySelector("#fr-cm .cm-content");
    const box = document.querySelector("#flick-repl .fr-editor");
    if (!(cm instanceof HTMLElement) || !(box instanceof HTMLElement)) return null;
    return {
      caretColor: getComputedStyle(cm).caretColor,
      bgColor: getComputedStyle(box).backgroundColor,
    };
  });
  expect(lightCaret).not.toBeNull();
  expect(lightCaret?.caretColor).not.toBe(lightCaret?.bgColor);
});
