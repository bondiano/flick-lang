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
test("the REPL :bc inspector and :doc Markdown view render rich interactive output without raw fences", async ({
  page,
}) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/flick-lang/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  const content = page.locator("#fr-cm .cm-content");
  await content.click();

  // Submit a documented function declaration.
  await page.keyboard.insertText(
    "/// Doubles an integer.\n///\n/// ```flick\n/// double 21\n/// ```\ndouble : Int -> Int\nlet double x = x + x",
  );
  await page.keyboard.press("Enter");
  await expect(page.locator(".fr-cell").first()).toContainText("Added to the session", { timeout: 20_000 });
  await expect(page.locator(".fr-cell").first().locator("code.fr-inline-code")).toContainText(":t <name>");

  // `:doc double` renders signature header + formatted Markdown without literal triple backticks.
  await page.keyboard.insertText(":doc double");
  await page.keyboard.press("Enter");
  const docCell = page.locator(".fr-cell").nth(1);
  await expect(docCell.locator(".fr-doc-header")).toContainText("double : Int -> Int", { timeout: 20_000 });
  await expect(docCell.locator(".fr-doc-body")).toContainText("Doubles an integer.");
  await expect(docCell.locator(".fr-doc-body pre code")).toContainText("double 21");
  expect(await docCell.locator(".fr-doc-body").textContent()).not.toContain("```");

  // `:bc double 21` opens the interactive Tier-1 register VM inspector.
  await page.keyboard.insertText(":bc double 21");
  await page.keyboard.press("Enter");
  const bcCell = page.locator(".fr-cell").nth(2);
  await expect(bcCell.locator(".fr-bc-station")).toContainText("TIER-1 VM", { timeout: 20_000 });
  await expect(bcCell.locator(".fr-bc-profile")).toHaveText("DEBUG");
  await expect(bcCell.locator(".fr-bc-fn").first()).toBeVisible();
  await expect(bcCell.locator(".fr-bc-ins").first()).toBeVisible();

  // Toggle Debug -> Release in place on the same cell.
  await bcCell.getByRole("button", { name: "Release", exact: true }).click();
  await expect(bcCell.locator(".fr-bc-profile")).toHaveText("RELEASE", { timeout: 20_000 });

  // Open the collapsible VM Image Pools drawer and switch to Raw CLI disassembly and back.
  await bcCell.locator(".fr-bc-pools-toggle").click();
  await expect(bcCell.locator(".fr-bc-pools-grid")).toBeVisible();
  await bcCell.getByRole("button", { name: "Raw", exact: true }).click();
  await expect(bcCell.locator(".fr-bc-raw")).toContainText("fn f");
  await bcCell.getByRole("button", { name: "Inspector", exact: true }).click();
  await expect(bcCell.locator(".fr-bc-fn").first()).toBeVisible();
});

test("the WASM VM REPL evaluates List.map after a polymorphic result", async ({ page }) => {
  await page.goto("/flick-lang/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  const editor = page.locator("#fr-cm .cm-content");
  await editor.click();
  await page.keyboard.insertText("map");
  await page.keyboard.press("Enter");
  await expect(page.locator(".fr-cell").first().locator(".fr-value-code")).toContainText("Functor", {
    timeout: 20_000,
  });

  await page.keyboard.insertText("List.map (fun x -> x * 10) [1,2,3,4,5,6]");
  await page.keyboard.press("Enter");
  const result = page.locator(".fr-cell").nth(1);
  await expect(result.locator(".fr-cell-engine")).toHaveText("vm");
  await result.locator(".fr-fold-btn").click({ timeout: 20_000 });
  await expect(result.locator(".fr-value-code")).toHaveText("[10, 20, 30, 40, 50, 60] : List Int");
});

test("the WASM VM REPL merges dynamic record spreads without changing the base", async ({ page }) => {
  await page.goto("/flick-lang/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });
  const vm = page.getByRole("button", { name: "VM", exact: true });
  if (await vm.getAttribute("aria-pressed") !== "true") await vm.click();
  await expect(vm).toHaveAttribute("aria-pressed", "true");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  const content = page.locator("#fr-cm .cm-content");
  let index = 0;
  const submit = async (source: string) => {
    await content.click();
    await page.keyboard.insertText(source);
    await page.keyboard.press("Enter");
    const cell = page.locator(".fr-cell").nth(index++);
    await expect(cell.locator(".fr-cell-engine")).toHaveText("vm", { timeout: 20_000 });
    return cell;
  };

  for (const source of [
    "let merge left right = { ...left; ...right }",
    "let base = { value = 1; kept = true }",
    'let changed = merge base { value = "right"; extra = 4 }',
  ]) {
    const cell = await submit(source);
    await expect(cell).toContainText("Added to the session", { timeout: 20_000 });
  }

  for (const [source, expected] of [
    ["changed.value", '"right" : String'],
    ["changed.kept", "true : Bool"],
    ["changed.extra", "4 : Int"],
    ["base.value", "1 : Int"],
  ] as const) {
    const cell = await submit(source);
    await expect(cell.locator(".fr-value-code")).toHaveText(expected, { timeout: 20_000 });
  }
});
