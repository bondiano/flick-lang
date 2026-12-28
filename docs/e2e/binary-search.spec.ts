// Binary Search in /tour/break/ and /play/?example=binary-search across EN and RU (#2765):
// runs with List.get_proven, fails with FLICK-T142 when `>=` is weakened to `>`,
// and runs again once restored.
import { readFileSync } from "node:fs";
import { expect, test } from "@playwright/test";
import { ready, replaceSource } from "./helpers.ts";

const SOURCE = readFileSync(new URL("../src/playground/examples/binary-search.fl", import.meta.url), "utf8");
const EXPECTED_OUTPUT = readFileSync(new URL("../src/playground/examples/binary-search.stdout", import.meta.url), "utf8").trim();

for (const locale of ["", "ru/"]) {
  test(`binary search proves midpoint bounds and rejects weakened guard (${locale || "en/"})`, async ({ page }) => {
    await page.goto(`/${locale}tour/break/`);
    await ready(page);
    await expect(page.locator(".cm-content")).toContainText("List.get_proven middle values", { timeout: 30_000 });
    await expect(page.locator(".fp-output")).toHaveText(EXPECTED_OUTPUT, { timeout: 30_000 });

    // Remove `=` from `if low >= high`: FLICK-T142 appears on the proven read.
    const broken = SOURCE.replace("if low >= high then break None", "if low > high then break None");
    await replaceSource(page, broken);
    await expect(page.locator(".fp-problems-panel")).toContainText("FLICK-T142", { timeout: 30_000 });
    await expect(page.locator(".fp-problems-panel")).toContainText("middle >= 0");
    await expect(page.locator(".fp-problems-panel")).toContainText("middle < List.length values");
    await expect(page.locator(".cm-line", { hasText: "List.get_proven middle values" }).locator(".cm-lintRange-error").first()).toBeVisible();

    // Restore `>=`: diagnostic clears and the example runs again with the exact output.
    await replaceSource(page, SOURCE);
    await expect(page.locator(".fp-status")).not.toHaveClass(/fp-bad/, { timeout: 30_000 });
    await expect(page.locator("#fp-run")).toBeEnabled({ timeout: 30_000 });
    await page.locator("#fp-run").click();
    await expect(page.locator(".fp-output")).toHaveText(EXPECTED_OUTPUT, { timeout: 30_000 });
  });
}

test("binary search example opens and runs from /play/ gallery", async ({ page }) => {
  await page.goto("/play/");
  await ready(page);
  await page.locator(".fp-gallery-button").click();
  await page.locator(".fp-gallery").getByRole("button", { name: "Binary search", exact: true }).click();
  await expect(page.locator(".cm-content")).toContainText("List.get_proven middle values", { timeout: 30_000 });
  await expect(page.locator("#fp-run")).toBeEnabled({ timeout: 30_000 });
  await page.locator("#fp-run").click();
  await expect(page.locator(".fp-output")).toHaveText(EXPECTED_OUTPUT, { timeout: 30_000 });
});
