// The playground runs a module's native suites in its program worker: the report, read-only test list & viewer, filtering, repeated runs and Stop.
import { expect, type Page, test } from "@playwright/test";
import { scanAccessibility } from "./a11y.ts";
import { replaceSource } from "./helpers.ts";

const ready = async (page: Page): Promise<void> => {
  await expect(page.locator(".fp-status")).not.toHaveClass(/fp-status-loading/, { timeout: 60_000 });
  await expect(page.locator(".fp-cm .cm-content")).toBeVisible();
};
const button = (page: Page, name: string) => page.getByRole("button", { name, exact: true });

test("Test list tab shows read-only selected cases and source preview without running bodies/hooks or passing the lesson", async ({ page }) => {
  await page.goto("/tour/hooks/");
  await ready(page);
  await expect(page.locator(".fp-output")).toContainText("hook: after_all", { timeout: 30_000 });
  await expect(page.locator(".fp-exit")).toContainText("Exit code 1");

  // Switching to Test list immediately switches the pane without clicking Run and never shows a fake passing exit bar.
  await button(page, "Test list").click();
  await expect(page.locator(".fp-testlist")).toBeVisible();
  await expect(page.locator(".fp-exit")).toHaveCount(0);
  await expect(page.locator(".fp-next-cta")).toHaveCount(0);

  const items = page.locator(".fp-test-item");
  await expect(items).toHaveCount(2, { timeout: 30_000 });
  await expect(items.nth(0)).toHaveAttribute("data-test-name", "Main > lifecycle > ordinary");
  await expect(items.nth(1)).toHaveAttribute("data-test-name", "Main > lifecycle > timeout (intentionally red)");

  // Clicking a test expands a read-only source preview (no editable input/textarea/contenteditable).
  await items.nth(0).locator(".fp-test-row").click();
  const viewer = items.nth(0).locator(".fp-test-viewer");
  await expect(viewer).toBeVisible();
  await expect(viewer.locator(".fp-test-fullname")).toHaveText("Main > lifecycle > ordinary");
  await expect(viewer.locator(".fp-test-hooks")).toContainText("before_all");
  const code = viewer.locator(".fp-test-code");
  await expect(code).toContainText('Platform.stdout_line "hook: body"');
  expect(await code.evaluate((el) => el instanceof HTMLElement && el.isContentEditable)).toBe(false);
  await expect(viewer.locator("textarea, input")).toHaveCount(0);

  // Read-only Test list & expanded source viewer have zero axe violations in both themes.
  for (const theme of ["light", "dark"] as const) {
    await page.evaluate((t) => { document.documentElement.dataset.theme = t; }, theme);
    expect(await scanAccessibility(page), `Test list ${theme} a11y`).toEqual([]);
  }

  // Returning to Output preserves the real failing test run (Exit code 1, not falsely accepted).
  await button(page, "Output").click();
  await expect(page.locator(".fp-exit")).toContainText("Exit code 1");
});

test("the filter selects cases by full name, and repeated runs use fresh workers", async ({ page }) => {
  await page.goto("/tour/each/");
  await ready(page);
  await expect(page.locator(".fp-output")).toContainText("3 passed", { timeout: 30_000 });
  await page.getByRole("textbox", { name: "Test filter" }).fill("Grace");
  for (let run = 0; run < 3; run++) {
    await button(page, "Run").click();
    await expect(page.locator(".fp-output")).toContainText("1 passed · 0 failed · 1 total", { timeout: 30_000 });
    await expect(page.locator(".fp-output")).not.toContainText("Ada");
  }
});

test("a module without suites says so in Tests mode, and Main still runs main", async ({ page }) => {
  await page.goto("/tour/each/");
  await ready(page);
  await replaceSource(page, 'module Main exposing (main)\n\nimport Host\nimport Platform\n\nmain : Unit ->{Host.Console} Unit\nlet main () = Platform.stdout_line "only main"\n');
  await expect(page.locator(".fp-status")).toContainText("Type-checked", { timeout: 30_000 });
  await button(page, "Run").click();
  await expect(page.locator(".fp-exit")).toContainText("No test suites in this module.", { timeout: 30_000 });
  await button(page, "Main").click();
  await button(page, "Run").click();
  await expect(page.locator(".fp-output")).toHaveText("only main", { timeout: 30_000 });
});

test("Stop interrupts a suite that never ends, and the next run starts clean", async ({ page }) => {
  await page.goto("/tour/hooks/");
  await ready(page);
  await expect(page.locator(".fp-output")).toContainText("hook: after_all", { timeout: 30_000 });
  await replaceSource(page, 'module Main\n\nimport Effect\n\nsuite "slow" {\n  test "forever" timeout 60000 { Effect.never () }\n}\n');
  await expect(page.locator(".fp-status")).toContainText("Type-checked", { timeout: 30_000 });
  await expect(button(page, "Stop")).toBeVisible({ timeout: 30_000 });
  await button(page, "Stop").click();
  await expect(page.locator(".fp-exit")).toContainText("Stopped", { timeout: 5_000 });
  await replaceSource(page, 'module Main\n\nimport Test exposing (expect, to)\n\nsuite "fast" {\n  test "sum" { expect (1 + 1) |> to.equal 2 }\n}\n');
  await expect(page.locator(".fp-output")).toContainText("1 passed · 0 failed · 1 total", { timeout: 30_000 });
});

test("the Russian testing lessons run the same report and show the read-only test list tab", async ({ page }) => {
  await page.goto("/ru/tour/fixtures/");
  await ready(page);
  await expect(page.locator(".fp-output")).toContainText("setup: fixture connection: expected 1, got 2", { timeout: 30_000 });
  const tab = page.getByRole("button", { name: "Список тестов", exact: true });
  await expect(tab).toBeVisible();
  await tab.click();
  await expect(page.locator(".fp-test-item")).toHaveCount(3, { timeout: 30_000 });
  await expect(page.locator(".fp-exit")).toHaveCount(0);
});
