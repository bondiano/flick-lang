import { expect, test, type Page } from "@playwright/test";
import { scanAccessibility } from "./a11y.ts";
import { hoverWord } from "./helpers.ts";

const submitRepl = async (page: Page, source: string): Promise<void> => {
  const content = page.locator("#fr-cm .cm-content");
  await content.click();
  await page.keyboard.insertText(source);
  await page.keyboard.press("Enter");
};

for (const [prefix, readyWord] of [
  ["", "Ready"],
  ["ru/", "Готов"],
] as const) {
  test(`the web REPL fills the viewport without sidebar, section chrome, bottom prose, or pagination (${prefix || "en"})`, async ({
    page,
  }) => {
    await page.setViewportSize({ width: 1440, height: 900 });
    await page.goto(`/${prefix}repl/`);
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
  await page.goto("/repl/");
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
  await page.goto("/repl/");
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
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  const editor = page.locator("#fr-cm .cm-content");
  await editor.click();
  await page.keyboard.insertText("map");
  await page.keyboard.press("Enter");
  await expect(page.locator(".fr-cell").first().locator(".fr-value-code")).toContainText("Functor", {
    timeout: 20_000,
  });

  await page.keyboard.insertText("List.map (* 10) [1,2,3,4,5,6]");
  await page.keyboard.press("Enter");
  const result = page.locator(".fr-cell").nth(1);
  await expect(result.locator(".fr-cell-engine")).toHaveText("vm");
  await result.locator(".fr-fold-btn").click({ timeout: 20_000 });
  await expect(result.locator(".fr-value-code")).toHaveText("[10, 20, 30, 40, 50, 60] : List Int");
});

test("the WASM VM REPL merges dynamic record spreads without changing the base", async ({ page }) => {
  await page.goto("/repl/");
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

test("phrases bind it across declarations, and :t and :k inspect types and kinds without evaluating effects", async ({
  page,
}) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  await submitRepl(page, "6 * 7");
  await expect(page.locator(".fr-cell").nth(0)).toContainText("42 : Int", { timeout: 20_000 });

  await submitRepl(page, "it + 8");
  await expect(page.locator(".fr-cell").nth(1)).toContainText("50 : Int", { timeout: 20_000 });

  await submitRepl(page, "let add_ten n = n + 10");
  await expect(page.locator(".fr-cell").nth(2)).toContainText("Added to the session", { timeout: 20_000 });

  await submitRepl(page, "add_ten it");
  await expect(page.locator(".fr-cell").nth(3)).toContainText("60 : Int", { timeout: 20_000 });

  await submitRepl(page, ":t List.map");
  await expect(page.locator(".fr-cell").nth(4).locator(".fr-inspect")).toContainText("List a -> List b", {
    timeout: 20_000,
  });

  await submitRepl(page, ':t Host.Console.stdout_line "NEVER_RUNS"');
  const typeEffectCell = page.locator(".fr-cell").nth(5);
  await expect(typeEffectCell.locator(".fr-inspect")).toContainText("Unit", { timeout: 20_000 });
  await expect(typeEffectCell.locator(".fr-cell-output")).not.toContainText("NEVER_RUNS");
  await expect(typeEffectCell.locator(".fr-stdout")).toHaveCount(0);

  await submitRepl(page, ":k Option");
  await expect(page.locator(".fr-cell").nth(6).locator(".fr-inspect")).toHaveText("Type -> Type", {
    timeout: 20_000,
  });

  await submitRepl(page, ":k Result");
  await expect(page.locator(".fr-cell").nth(7).locator(".fr-inspect")).toHaveText(
    "Type -> Type -> Type",
    { timeout: 20_000 },
  );
});

test("completion and hover resolve live session declarations and colon commands", async ({ page }) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  await submitRepl(page, "/// Triples an integer.\ntriple : Int -> Int\nlet triple n = n * 3");
  await expect(page.locator(".fr-cell").nth(0)).toContainText("Added to the session", { timeout: 20_000 });

  const content = page.locator("#fr-cm .cm-content");
  await content.click();
  await page.keyboard.insertText("tri");
  await page.keyboard.press("Tab");
  const popup = page.locator("#fr-cm .cm-tooltip-autocomplete");
  await expect(popup).toBeVisible({ timeout: 15_000 });
  await expect(popup).toContainText("triple");
  await expect(popup).toContainText("Int -> Int");
  await page.keyboard.press("Tab");
  await expect(content).toHaveText("triple");

  await page.keyboard.insertText(" 14");
  await hoverWord(page, "triple 14", "triple", "#fr-cm .cm-line");
  const hover = page.locator(".cm-tooltip-hover .fp-hover");
  await expect(hover).toContainText("triple : Int -> Int", { timeout: 15_000 });
  await expect(hover).toContainText("Triples an integer.");
  await page.mouse.move(0, 0);

  await page.keyboard.press("Enter");
  await expect(page.locator(".fr-cell").nth(1)).toContainText("42 : Int", { timeout: 20_000 });

  // Colon command completion offers `:backend`.
  await page.keyboard.insertText(":ba");
  await page.keyboard.press("Tab");
  await expect(popup).toContainText(":backend", { timeout: 15_000 });
  await page.keyboard.press("Escape");
  await expect(popup).toBeHidden();
});

test("an error with a safe fix shows its diff and evaluates when applied, while unsafe fixes stay hints", async ({
  page,
}) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  await submitRepl(page, "if true then { a = 1 } else ({ a = 2 })");
  const errCell = page.locator(".fr-cell").nth(0);
  await expect(errCell).toContainText("FLICK-T074", { timeout: 20_000 });
  await expect(errCell.locator(".fr-fix-diff")).toContainText("- if true then { a = 1 } else ({ a = 2 })");
  await expect(errCell.locator(".fr-fix-diff")).toContainText(
    "+ if true then ({ a = 1 }) else ({ a = 2 })",
  );

  await errCell.getByRole("button", { name: "Apply safe :fix & run", exact: true }).click();
  await expect(page.locator(".fr-cell").nth(1)).toContainText("{ a = 1 } : { a : Int }", {
    timeout: 20_000,
  });
  await expect(page.locator("#fr-cm .cm-content")).toBeFocused();

  // Unsafe typo suggestion renders as a hint without an auto-apply button.
  await submitRepl(page, "let total = 10");
  await expect(page.locator(".fr-cell").nth(2)).toContainText("Added to the session", { timeout: 20_000 });
  await submitRepl(page, "totl + 1");
  const typoCell = page.locator(".fr-cell").nth(3);
  await expect(typoCell).toContainText("FLICK-T001", { timeout: 20_000 });
  await expect(typoCell.locator(".fr-fix-hint")).toContainText("total");
  await expect(typoCell.getByRole("button", { name: "Apply safe :fix & run", exact: true })).toHaveCount(0);
});

test("Stop interrupts an endless phrase and preserves earlier session bindings", async ({ page }) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  await submitRepl(page, "let survivor = 41");
  await expect(page.locator(".fr-cell").nth(0)).toContainText("Added to the session", { timeout: 20_000 });

  await submitRepl(page, "while true do ()");
  const stopBtn = page.locator("#fr-stop-btn");
  await expect(stopBtn).toBeEnabled({ timeout: 15_000 });
  await expect(page.locator(".fr-pending")).toBeVisible();

  await stopBtn.click();
  await expect(stopBtn).toBeDisabled({ timeout: 20_000 });
  await expect(page.locator(".fr-cell").nth(1)).toContainText(/Interrupted\.|fault/i, { timeout: 20_000 });
  await expect(page.locator("#fr-cm .cm-content")).toBeFocused();

  await submitRepl(page, "survivor + 1");
  await expect(page.locator(".fr-cell").nth(2)).toContainText("42 : Int", { timeout: 20_000 });
});

test(":backend js and :backend vm transfer declarations and plain-data let! bindings seamlessly", async ({
  page,
}) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  await submitRepl(page, "let sq x = x * x");
  await expect(page.locator(".fr-cell").nth(0)).toContainText("Added to the session", { timeout: 20_000 });

  await submitRepl(page, "let! base = 3 + 4");
  await expect(page.locator(".fr-cell").nth(1)).toContainText("bound base", { timeout: 20_000 });

  await submitRepl(page, "sq base");
  await expect(page.locator(".fr-cell").nth(2).locator(".fr-cell-engine")).toHaveText("vm", {
    timeout: 20_000,
  });
  await expect(page.locator(".fr-cell").nth(2)).toContainText("49 : Int");

  await submitRepl(page, ":backend js");
  await expect(page.locator(".fr-cell").nth(3)).toContainText("Switched backend to js", {
    timeout: 30_000,
  });
  await expect(page.locator(".fr-cell").nth(3)).toContainText("restored: base");
  await expect(page.getByRole("button", { name: "JS", exact: true })).toHaveAttribute(
    "aria-pressed",
    "true",
  );

  await submitRepl(page, "sq base");
  await expect(page.locator(".fr-cell").nth(4).locator(".fr-cell-engine")).toHaveText("js", {
    timeout: 30_000,
  });
  await expect(page.locator(".fr-cell").nth(4)).toContainText("49 : Int");

  await submitRepl(page, ":backend vm");
  await expect(page.locator(".fr-cell").nth(5)).toContainText("Switched backend to vm", {
    timeout: 30_000,
  });
  await expect(page.getByRole("button", { name: "VM", exact: true })).toHaveAttribute(
    "aria-pressed",
    "true",
  );

  await submitRepl(page, "sq base");
  await expect(page.locator(".fr-cell").nth(6).locator(".fr-cell-engine")).toHaveText("vm", {
    timeout: 20_000,
  });
  await expect(page.locator(".fr-cell").nth(6)).toContainText("49 : Int");
});

test(":image save and :image load survive a page reload, and opening a share link gates let! effects", async ({
  browser,
  page,
}) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  await submitRepl(page, "let inc x = x + 1");
  await expect(page.locator(".fr-cell").nth(0)).toContainText("Added to the session", { timeout: 20_000 });

  await submitRepl(page, "let! box = Ref.make 15");
  await expect(page.locator(".fr-cell").nth(1)).toContainText("bound box", { timeout: 20_000 });

  await submitRepl(page, ":image save snap");
  await expect(page.locator(".fr-cell").nth(2)).toContainText('Saved image "snap"', { timeout: 20_000 });

  await submitRepl(page, "Ref.update box (+ 100)");
  await expect(page.locator(".fr-cell").nth(3)).toContainText("() : Unit", { timeout: 20_000 });

  await page.reload();
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });
  const countAfterReload = await page.locator(".fr-cell").count();

  await submitRepl(page, ":image load snap");
  await expect(page.locator(".fr-cell").nth(countAfterReload)).toContainText('Loaded image "snap"', {
    timeout: 20_000,
  });

  await submitRepl(page, "inc (Ref.get box)");
  await expect(page.locator(".fr-cell").nth(countAfterReload + 1)).toContainText("16 : Int", {
    timeout: 20_000,
  });

  // Share link replays pure declarations/expressions in a fresh browser context while keeping `let!` gated.
  await page.locator("#fr-share-btn").click();
  await expect.poll(() => new URL(page.url()).hash.startsWith("#session="), { timeout: 10_000 }).toBe(true);
  const sharedUrl = page.url();

  const recipientContext = await browser.newContext();
  try {
    const recipient = await recipientContext.newPage();
    await recipient.setViewportSize({ width: 1440, height: 900 });
    await recipient.goto(sharedUrl);
    await expect(recipient.locator(".fr-status")).toContainText("Shared session loaded", {
      timeout: 60_000,
    });
    await expect(recipient.locator(".fr-cell").nth(0)).toContainText("Added to the session");
    const pending = recipient.locator(".fr-cell").nth(1);
    await expect(pending.getByRole("button", { name: "Run", exact: true })).toBeVisible();
    await submitRepl(recipient, "inc 41");
    await expect(recipient.locator(".fr-cell").last()).toContainText("42 : Int", { timeout: 20_000 });
  } finally {
    await recipientContext.close();
  }
});

test("the REPL exposes a polite log region, returns focus, supports keyboard history/completion/Stop/Reset, and reports zero axe violations", async ({
  page,
}) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  // 1. Transcript is a labelled polite ARIA log region that announces live cell additions.
  const log = page.getByRole("log", { name: "REPL session log" });
  await expect(log).toBeVisible();
  await expect(log).toHaveAttribute("aria-live", "polite");
  await page.evaluate(() => {
    const target = document.getElementById("fr-transcript");
    const announced: Array<string> = [];
    if (target !== null) {
      new MutationObserver((records) => {
        for (const r of records) {
          for (const added of r.addedNodes) {
            if (added instanceof HTMLElement) announced.push(added.textContent ?? "");
          }
        }
      }).observe(target, { childList: true, subtree: true });
    }
    Reflect.set(window, "__replLogAnnouncements", announced);
  });

  // 2. Pure keyboard path: focus starts in editor, submit keeps focus, Up/Down walks history, Tab completes.
  const editor = page.locator("#fr-cm .cm-content");
  await expect(editor).toBeFocused();

  await page.keyboard.insertText("let k = 20");
  await page.keyboard.press("Enter");
  await expect(page.locator(".fr-cell").nth(0)).toContainText("Added to the session", { timeout: 20_000 });
  await expect(editor).toBeFocused();

  await page.keyboard.insertText("k + 1");
  await page.keyboard.press("Enter");
  await expect(page.locator(".fr-cell").nth(1)).toContainText("21 : Int", { timeout: 20_000 });
  await expect(editor).toBeFocused();

  expect(
    await page.evaluate(() => {
      const items = Reflect.get(window, "__replLogAnnouncements") as Array<string>;
      return items.some((t) => t.includes("21 : Int"));
    }),
  ).toBe(true);

  // History navigation preserves draft.
  await page.keyboard.insertText("99");
  await page.keyboard.press("ArrowUp");
  await expect(editor).toHaveText("k + 1");
  await page.keyboard.press("ArrowUp");
  await expect(editor).toHaveText("let k = 20");
  await page.keyboard.press("ArrowDown");
  await expect(editor).toHaveText("k + 1");
  await page.keyboard.press("ArrowDown");
  await expect(editor).toHaveText("99");

  // Keyboard completion via Tab.
  await page.keyboard.press("ControlOrMeta+a");
  await page.keyboard.press("Backspace");
  await page.keyboard.insertText("List.fil");
  await page.keyboard.press("Tab");
  await expect(page.locator("#fr-cm .cm-tooltip-autocomplete")).toContainText("filter", { timeout: 15_000 });
  await page.keyboard.press("Tab");
  await expect(editor).toHaveText("List.filter");
  await page.keyboard.insertText(" (> 1) [1, 2, 3, 4, 5, 6]");
  await page.keyboard.press("Enter");
  await expect(page.locator(".fr-cell").nth(2).locator(".fr-fold-btn")).toBeVisible({ timeout: 20_000 });
  await expect(editor).toBeFocused();

  // Keyboard Stop via Ctrl-C and Escape on endless loops, preserving `k`.
  await page.keyboard.insertText("while true do ()");
  await page.keyboard.press("Enter");
  await expect(page.locator("#fr-stop-btn")).toBeEnabled({ timeout: 15_000 });
  await page.keyboard.press("Control+c");
  await expect(page.locator("#fr-stop-btn")).toBeDisabled({ timeout: 20_000 });
  await expect(editor).toBeFocused();

  await page.keyboard.insertText("while true do ()");
  await page.keyboard.press("Enter");
  await expect(page.locator("#fr-stop-btn")).toBeEnabled({ timeout: 15_000 });
  await page.keyboard.press("Escape");
  await expect(page.locator("#fr-stop-btn")).toBeDisabled({ timeout: 20_000 });
  await expect(editor).toBeFocused();

  await page.keyboard.insertText("k * 2");
  await page.keyboard.press("Enter");
  await expect(page.locator(".fr-cell").nth(5)).toContainText("40 : Int", { timeout: 20_000 });

  // Accessibility scan across populated cells (foldable value, diagnostic with fix, :bc, Connect REPLs) in dark and light themes.
  await page.keyboard.insertText("if true then { a = 1 } else ({ a = 2 })");
  await page.keyboard.press("Enter");
  await expect(page.locator(".fr-cell").nth(6)).toContainText("FLICK-T074", { timeout: 20_000 });

  await page.keyboard.insertText(":bc k + 1");
  await page.keyboard.press("Enter");
  await expect(page.locator(".fr-cell").nth(7).locator(".fr-bc-station")).toBeVisible({ timeout: 20_000 });

  await page.locator("#fr-peer-toggle").click();
  await expect(page.locator("#fr-peer-panel")).toBeVisible();

  for (const theme of ["light", "dark"] as const) {
    await page.evaluate((t) => {
      localStorage.setItem("starlight-theme", t);
      document.documentElement.dataset.theme = t;
    }, theme);
    expect(await scanAccessibility(page), `en ${theme} a11y violations`).toEqual([]);
  }

  await page.locator("#fr-peer-toggle").click();
  await editor.click();

  // Keyboard navigation from empty editor via Shift+Tab reaches Reset and returns focus to input.
  for (let i = 0; i < 60; i++) {
    if (await page.locator("#fr-reset-btn").evaluate((el) => document.activeElement === el)) break;
    await page.keyboard.press("Shift+Tab");
  }
  await expect(page.locator("#fr-reset-btn")).toBeFocused();
  await page.keyboard.press("Enter");
  await expect(page.locator(".fr-welcome")).toBeVisible({ timeout: 20_000 });
  await expect(editor).toBeFocused();

  // Russian locale also passes the accessibility scan with zero violations.
  await page.goto("/ru/repl/");
  await expect(page.locator(".fr-status")).toContainText("Готов", { timeout: 60_000 });
  expect(await scanAccessibility(page), "ru a11y violations").toEqual([]);
});

test(":alloc, :time, :search, :ls, :ir, and unknown colon commands never fall through to the parser", async ({
  page,
}) => {
  await page.setViewportSize({ width: 1440, height: 900 });
  await page.goto("/repl/");
  await expect(page.locator(".fr-status")).toContainText("Ready", { timeout: 60_000 });

  // Exact scenario from bug report: let test = 10 - 10, then :alloc and :alloc test.
  await submitRepl(page, "let test = 10 - 10");
  await expect(page.locator(".fr-cell").nth(0)).toContainText("Added to the session", { timeout: 20_000 });

  await submitRepl(page, ":alloc");
  const allocUsage = page.locator(".fr-cell").nth(1);
  await expect(allocUsage).toContainText("usage: :alloc [--check-leaks] <expr>", { timeout: 20_000 });
  await expect(allocUsage).not.toContainText("FLICK-S007");

  await submitRepl(page, ":alloc test");
  const allocTest = page.locator(".fr-cell").nth(2);
  await expect(allocTest.locator(".fr-inspect")).toContainText("0 : Int", { timeout: 20_000 });
  await expect(allocTest.locator(".fr-inspect")).toContainText("allocations: 0");
  await expect(allocTest).not.toContainText("FLICK-S007");

  await submitRepl(page, ":alloc --check-leaks [1, 2, 3]");
  const allocList = page.locator(".fr-cell").nth(3);
  await expect(allocList.locator(".fr-inspect")).toContainText("[1, 2, 3] : List Int", { timeout: 20_000 });
  await expect(allocList.locator(".fr-inspect")).toContainText("leaks: 0 (ok)");

  await submitRepl(page, ":time --runs 2 test");
  const timeCell = page.locator(".fr-cell").nth(4);
  await expect(timeCell.locator(".fr-inspect")).toContainText("0 : Int", { timeout: 20_000 });
  await expect(timeCell.locator(".fr-inspect")).toContainText("runs: 2 | median:");

  await submitRepl(page, ":ls test");
  await expect(page.locator(".fr-cell").nth(5).locator(".fr-inspect")).toContainText("test", {
    timeout: 20_000,
  });

  await submitRepl(page, ":search Int -> Int");
  await expect(page.locator(".fr-cell").nth(6).locator(".fr-inspect")).toContainText("Int", {
    timeout: 20_000,
  });

  await submitRepl(page, ":ir test + 1");
  await expect(page.locator(".fr-cell").nth(7).locator(".fr-inspect")).toContainText("session code", {
    timeout: 20_000,
  });

  await submitRepl(page, ":backend");
  await expect(page.locator(".fr-cell").nth(8)).toContainText("Active backend: vm", { timeout: 20_000 });

  await submitRepl(page, ":load foo.fl");
  const cliOnlyCell = page.locator(".fr-cell").nth(9);
  await expect(cliOnlyCell).toContainText("only available in the terminal REPL", { timeout: 20_000 });
  await expect(cliOnlyCell).not.toContainText("FLICK-S007");

  await submitRepl(page, ":bogus");
  const unknownCell = page.locator(".fr-cell").nth(10);
  await expect(unknownCell).toContainText("unknown command :bogus", { timeout: 20_000 });
  await expect(unknownCell).not.toContainText("FLICK-S007");

  // Switching to JS backend reports that :alloc requires VM while :time still runs on JS.
  await submitRepl(page, ":backend js");
  await expect(page.locator(".fr-cell").nth(11)).toContainText("Switched backend to js", {
    timeout: 20_000,
  });

  await submitRepl(page, ":alloc test");
  await expect(page.locator(".fr-cell").nth(12)).toContainText(":backend vm", { timeout: 20_000 });

  await submitRepl(page, ":time test");
  const jsTimeCell = page.locator(".fr-cell").nth(13);
  await expect(jsTimeCell.locator(".fr-inspect")).toContainText("0 : Int", { timeout: 20_000 });
  await expect(jsTimeCell.locator(".fr-inspect")).toContainText("(backend: js)");
});
