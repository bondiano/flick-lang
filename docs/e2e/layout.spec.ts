import { expect, test } from "@playwright/test";
import { scanAccessibility } from "./a11y.ts";

for (const locale of ["en", "ru"]) {
  test(`documentation centers a readable column within the main pane (${locale})`, async ({ page }) => {
    for (const width of [390, 800, 1024, 1152, 1440, 1920, 2560]) {
      await page.setViewportSize({ width, height: 1000 });
      await page.goto(`/${locale === "ru" ? "ru/" : ""}start/why/`);
      const heading = await page.locator("h1#_top").boundingBox();
      const article = await page.locator(".sl-markdown-content").boundingBox();
      const pane = await page.locator(".main-pane").boundingBox();
      const sidebar = await page.locator(".site-docs-sidebar").boundingBox();
      const metrics = await page.locator(".sl-markdown-content").evaluate((element) => {
        const panel = element.closest(".content-panel");
        if (panel === null) throw new Error("missing content panel");
        const style = getComputedStyle(panel);
        return {
          rootFont: Number.parseFloat(getComputedStyle(document.documentElement).fontSize),
          paddingLeft: Number.parseFloat(style.paddingLeft),
          paddingRight: Number.parseFloat(style.paddingRight),
        };
      });
      if (heading === null || article === null || pane === null) throw new Error("missing article layout");
      const sidebarRight = sidebar === null ? 0 : sidebar.x + sidebar.width;
      expect(Math.abs(pane.x - sidebarRight), `${width}px: pane beside sidebar`).toBeLessThan(1);
      const availableWidth = pane.width - metrics.paddingLeft - metrics.paddingRight;
      const expectedWidth = Math.min(56 * metrics.rootFont, availableWidth);
      expect(Math.abs(article.width - expectedWidth), `${width}px: readable column width`).toBeLessThan(1);
      const leftInset = article.x - pane.x;
      const rightInset = pane.x + pane.width - article.x - article.width;
      expect(leftInset, `${width}px: left inset`).toBeGreaterThanOrEqual(16);
      expect(rightInset, `${width}px: right inset`).toBeGreaterThanOrEqual(16);
      expect(Math.abs(leftInset - rightInset), `${width}px: centered column`).toBeLessThan(1);
      expect(Math.abs(heading.x - article.x), `${width}px: heading alignment`).toBeLessThan(1);
      expect(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)).toBe(true);
    }
  });
}

for (const width of [1440, 1920, 2560]) {
  test(`the tour uses the available width at ${width}px`, async ({ page }) => {
    await page.setViewportSize({ width, height: 1200 });
    await page.goto("/tour/program/");
    const lesson = await page.locator(".tour-lesson").boundingBox();
    const prose = await page.locator(".tour-prose").boundingBox();
    const editor = await page.locator(".tour-editor").boundingBox();
    expect(lesson).not.toBeNull();
    expect(prose).not.toBeNull();
    expect(editor).not.toBeNull();
    if (lesson === null || prose === null || editor === null) throw new Error("missing tour layout");
    expect(lesson.x + lesson.width).toBeGreaterThan(width - 64);
    const rootFont = await page.evaluate(() => Number.parseFloat(getComputedStyle(document.documentElement).fontSize));
    expect(prose.width).toBeLessThanOrEqual(28 * rootFont + 1);
    expect(editor.x).toBeGreaterThan(prose.x + prose.width);
    expect(editor.width).toBeGreaterThan(500);
  });
}

for (const [locale, name] of [["", "Hello"], ["ru/", "Приветствие"]] as const) {
  for (const width of [390, 1440]) {
    test(`the example picker opens below its button (${locale || "en/"}, ${width}px)`, async ({ page }) => {
      await page.setViewportSize({ width, height: 900 });
      await page.goto(`/${locale}play/`);
      const button = page.locator(".fp-gallery-button");
      await button.click();
      const gallery = page.locator(".fp-gallery");
      await expect(gallery).toBeVisible();
      const trigger = await button.boundingBox();
      const panel = await gallery.boundingBox();
      if (trigger === null || panel === null) throw new Error("missing example picker");
      expect(panel.y).toBeGreaterThanOrEqual(trigger.y + trigger.height);
      expect(panel.y - trigger.y - trigger.height).toBeLessThanOrEqual(12);
      expect(Math.abs(panel.x - trigger.x)).toBeLessThanOrEqual(8);
      expect(panel.x + panel.width).toBeLessThanOrEqual(width);
      expect(panel.y + panel.height).toBeLessThanOrEqual(900);
      await page.keyboard.press("Escape");
      await expect(gallery).toBeHidden();
      await expect(button).toBeFocused();
      await page.keyboard.press("Enter");
      await expect(gallery).toBeVisible();
      await gallery.getByRole("button", { name, exact: true }).click();
      await expect(gallery).toBeHidden();
      await expect(button).toContainText(name);
      await button.click();
      await page.mouse.click(width - 2, 65);
      await expect(gallery).toBeHidden();
    });
  }
}

test("a narrow tour stacks its text and editor without horizontal overflow", async ({ page }) => {
  await page.setViewportSize({ width: 390, height: 844 });
  await page.goto("/ru/tour/program/");
  const prose = await page.locator(".tour-prose").boundingBox();
  const editor = await page.locator(".tour-editor").boundingBox();
  if (prose === null || editor === null) throw new Error("missing tour layout");
  expect(editor.y).toBeGreaterThanOrEqual(prose.y + prose.height);
  expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBeLessThanOrEqual(390);
});

test("playground button labels are vertically centered", async ({ page }) => {
  for (const width of [390, 1440]) {
    await page.setViewportSize({ width, height: 900 });
    await page.goto("/play/");
    await page.evaluate(() => document.fonts.ready);
    for (const selector of [".fp-gallery-button", ".fp-primary", ".fp-result .fp-choice"]) {
      const offset = await page.locator(selector).first().evaluate((button) => {
        const context = document.createElement("canvas").getContext("2d");
        const walker = document.createTreeWalker(button, NodeFilter.SHOW_TEXT);
        let label: Node | null = null;
        while (walker.nextNode()) {
          if ((walker.currentNode.textContent ?? "").trim().length > 0) {
            label = walker.currentNode;
            break;
          }
        }
        if (context === null || label === null) throw new Error("missing button label");
        const style = getComputedStyle(button);
        context.font = `${style.fontWeight} ${style.fontSize} ${style.fontFamily}`;
        const capitals = context.measureText("H");
        const range = document.createRange();
        range.selectNode(label);
        const baseline = range.getBoundingClientRect().top + capitals.fontBoundingBoxAscent;
        const box = button.getBoundingClientRect();
        return baseline - capitals.actualBoundingBoxAscent / 2 - (box.top + box.height / 2);
      });
      expect(Math.abs(offset), `${selector} at ${width}px`).toBeLessThan(1);
    }
  }
});

test("tour toolbar buttons, icons, and pane headers stay vertically aligned", async ({ page }) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/tour/app-tests/");
  await page.evaluate(() => document.fonts.ready);
  await page.waitForSelector(".fp-toolbar button");

  const metrics = await page.evaluate(() => {
    const leftHeader = document.querySelector(".fp-source .fp-pane-header")?.getBoundingClientRect();
    const rightHeader = document.querySelector(".fp-result .fp-pane-header")?.getBoundingClientRect();
    const controls = [...document.querySelectorAll<HTMLElement>(".fp-toolbar > div > button, .fp-toolbar .fp-segmented, .fp-toolbar .fp-more-trigger")]
      .map((el) => {
        const r = el.getBoundingClientRect();
        return { cls: el.className, height: r.height, midY: r.top + r.height / 2 };
      })
      .filter((c) => c.height > 0);
    const icons = [...document.querySelectorAll<HTMLElement>(".fp-toolbar button")]
      .map((btn) => {
        const r = btn.getBoundingClientRect();
        const svg = btn.querySelector("svg")?.getBoundingClientRect();
        if (r.height === 0 || svg === undefined) return null;
        return { text: btn.textContent?.trim() || btn.getAttribute("aria-label") || "", delta: (svg.top + svg.height / 2) - (r.top + r.height / 2) };
      })
      .filter((item): item is NonNullable<typeof item> => item !== null);
    return {
      leftH: leftHeader?.height ?? 0,
      rightH: rightHeader?.height ?? 0,
      controls,
      icons,
    };
  });

  expect(Math.abs(metrics.leftH - metrics.rightH), "pane headers match height").toBeLessThan(1);
  expect(metrics.controls.length).toBeGreaterThan(3);
  const refMidY = metrics.controls[0]!.midY;
  const refH = metrics.controls[0]!.height;
  for (const c of metrics.controls) {
    expect(Math.abs(c.height - refH), `${c.cls} height`).toBeLessThan(1);
    expect(Math.abs(c.midY - refMidY), `${c.cls} vertical center`).toBeLessThan(1);
  }
  for (const icon of metrics.icons) {
    expect(Math.abs(icon.delta), `${icon.text} icon center`).toBeLessThan(1);
  }
});

test("table of contents highlights the section being read across scroll, clicks, and mobile viewports", async ({ page }) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/ru/reference/gadts/");
  const currentDesktop = page.locator(".flick-toc a[aria-current='true']");
  await expect(currentDesktop).toHaveCount(1);
  await expect(currentDesktop).toHaveAttribute("href", "#_top");

  await page.locator("#равноправие, #равенство-типов").first().scrollIntoViewIfNeeded();
  await page.evaluate(() => {
    const target = document.getElementById("равенство-типов");
    if (target) window.scrollTo(0, window.scrollY + target.getBoundingClientRect().top - 80);
  });
  await expect(currentDesktop).toHaveAttribute("href", "#равенство-типов");

  // Clicking the final TOC entry highlights it even when the section is shorter than the viewport.
  await page.locator(".flick-toc a[href='#ограничения']").click();
  await expect(currentDesktop).toHaveAttribute("href", "#ограничения");

  await expect(page.locator("#ограничения")).toBeInViewport();

  // A late hashchange pins the anchor again. Interrupt it without starting a second native navigation.
  await page.evaluate(() => {
    window.dispatchEvent(new HashChangeEvent("hashchange"));
    window.scrollTo({ top: 0, behavior: "instant" });
  });
  await expect.poll(() => page.evaluate(() => window.scrollY)).toBe(0);
  await expect(currentDesktop).toHaveAttribute("href", "#_top");

  // Mobile TOC highlights the parent H2 even when reading a nested H3 subsection.
  await page.setViewportSize({ width: 390, height: 844 });
  await page.goto("/ru/api/action/");
  const currentMobile = page.locator(".flick-mobile-toc a[aria-current='true']");
  await expect(currentMobile).toHaveAttribute("href", "#_top");
  const nested = await page.evaluate(() => {
    const subLink = document.querySelector<HTMLAnchorElement>(".flick-toc-list .flick-toc-list a[href^='#']");
    const topLink = subLink?.closest(".flick-toc > .flick-toc-list > li")?.querySelector<HTMLAnchorElement>(":scope > a[href^='#']");
    const target = subLink ? document.getElementById(decodeURIComponent(subLink.getAttribute("href")?.slice(1) ?? "")) : null;
    if (!target || !topLink) return null;
    window.scrollTo(0, window.scrollY + target.getBoundingClientRect().top - 120);
    return topLink.getAttribute("href");
  });
  expect(nested).toBe("#types");
  await expect(currentMobile).toHaveAttribute("href", "#types");
});

for (const [locale, readyWord] of [
  ["", "Ready"],
  ["ru/", "Готов"],
] as const) {
  test(`the web REPL avoids horizontal scroll at 360px and desktop width, wraps long values, and keeps the input visible with an on-screen keyboard (${locale || "en"})`, async ({
    page,
  }) => {
    await page.setViewportSize({ width: 360, height: 640 });
    await page.goto(`/${locale}repl/`);
    await expect(page.locator(".fr-status")).toContainText(readyWord, { timeout: 60_000 });
    await expect(page.locator("#fr-cm .cm-content")).toBeVisible();

    expect(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)).toBe(true);
    expect(await scanAccessibility(page), `360px ${locale || "en"} a11y`).toEqual([]);

    for (const selector of [
      "#fr-stop-btn",
      "#fr-reset-btn",
      "#fr-share-btn",
      "#fr-peer-toggle",
      "#fr-cm",
      "#fr-run-btn",
    ]) {
      const box = await page.locator(selector).boundingBox();
      expect(box, `${selector} visible at 360px`).not.toBeNull();
      if (box !== null) {
        expect(box.x, `${selector} left >= 0`).toBeGreaterThanOrEqual(0);
        expect(box.x + box.width, `${selector} right <= 360`).toBeLessThanOrEqual(360.5);
      }
    }

    // Long unspaced values and wide diagnostics wrap or scroll internally without horizontal page overflow.
    const editor = page.locator("#fr-cm .cm-content");
    await editor.click();
    await page.keyboard.insertText(`"${"abcdefghij".repeat(24)}"`);
    await page.keyboard.press("Enter");

    const valueCell = page.locator(".fr-cell").nth(0);
    await expect(valueCell.locator(".fr-value-code")).toContainText("abcdefghij", { timeout: 20_000 });
    const cellBox = await valueCell.boundingBox();
    const valueBox = await valueCell.locator(".fr-value-code").boundingBox();
    if (cellBox === null || valueBox === null) throw new Error("missing value cell");
    expect(cellBox.x).toBeGreaterThanOrEqual(0);
    expect(cellBox.x + cellBox.width).toBeLessThanOrEqual(360.5);
    expect(valueBox.height, "240-char value wraps across multiple lines at 360px").toBeGreaterThan(40);
    expect(await page.evaluate(() => document.documentElement.scrollWidth <= 360)).toBe(true);

    await page.keyboard.insertText(`1 + "${"z".repeat(80)}"`);
    await page.keyboard.press("Enter");
    await expect(page.locator(".fr-cell").nth(1)).toContainText("FLICK-T003", { timeout: 20_000 });
    expect(await page.evaluate(() => document.documentElement.scrollWidth <= 360)).toBe(true);

    // Shrinking viewport height when an on-screen keyboard opens keeps the input editor visible.
    await page.setViewportSize({ width: 360, height: 300 });
    await editor.click();
    const header = await page.locator(".site-frame-header").boundingBox();
    const promptRow = await page.locator(".fr-prompt-row").boundingBox();
    const cmBox = await page.locator("#fr-cm").boundingBox();
    const runBox = await page.locator("#fr-run-btn").boundingBox();
    if (header === null || promptRow === null || cmBox === null || runBox === null) {
      throw new Error("missing prompt geometry at 360x300");
    }
    expect(promptRow.y).toBeGreaterThanOrEqual(header.y + header.height - 1);
    expect(promptRow.y + promptRow.height).toBeLessThanOrEqual(300.5);
    expect(cmBox.height).toBeGreaterThanOrEqual(32);
    expect(runBox.x + runBox.width).toBeLessThanOrEqual(360.5);
    expect(await page.evaluate(() => document.documentElement.scrollWidth <= 360)).toBe(true);

    // Desktop width (1440x900) stays full-bleed with zero horizontal overflow and zero a11y violations.
    await page.setViewportSize({ width: 1440, height: 900 });
    expect(await page.evaluate(() => document.documentElement.scrollWidth <= 1440)).toBe(true);
    expect(await page.evaluate(() => document.documentElement.scrollHeight <= 900)).toBe(true);
    expect(await scanAccessibility(page), `1440px ${locale || "en"} a11y`).toEqual([]);
  });
}
