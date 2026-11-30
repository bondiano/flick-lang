import { readFileSync } from "node:fs";
import { expect, test } from "@playwright/test";
import { ready, replaceSource } from "./helpers.ts";

// The playground uses one virtual Main.fl file.
const source = readFileSync(new URL("../../tests/run/codegen/record_spread.fl", import.meta.url), "utf8")
  .replace(/^module App\.Main /m, "module Main ");
const expected = readFileSync(new URL("../../tests/run/codegen/record_spread.stdout", import.meta.url), "utf8").trim();

for (const profile of ["Debug", "Release"]) {
  test(`record spreads preserve types, order and sharing in the browser (${profile})`, async ({ page }) => {
    await page.goto("/flick-lang/play/");
    await ready(page);
    await page.getByRole("button", { name: profile, exact: true }).click();
    await replaceSource(page, source);
    await expect(page.locator(".fp-status")).toContainText("Type-checked", { timeout: 30_000 });
    await page.getByRole("button", { name: "Run", exact: true }).click();
    await expect(page.locator(".fp-output")).toHaveText(expected, { timeout: 60_000 });
  });
}
