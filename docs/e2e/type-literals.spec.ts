import { readFileSync } from "node:fs";
import { expect, test } from "@playwright/test";
import { ready, replaceSource } from "./helpers.ts";

test("type-level numbers and symbols reduce in the WASM compiler as they do natively", async ({ page }) => {
  // the astral comment moves every later span past a UTF-16 surrogate pair
  const source = "// 🦔\n" + readFileSync(new URL("../../tests/run/codegen/type_literals.fl", import.meta.url), "utf8");
  await page.goto("/play/");
  await ready(page);
  await replaceSource(page, source);
  await expect(page.locator(".fp-status")).toContainText("Type-checked", { timeout: 30_000 });
  await page.getByRole("button", { name: "Run", exact: true }).click();
  await expect(page.locator(".fp-output")).toContainText(/rebuilt\s+🙂ё\s+first toy\s+last toy\s+past 64 bits\s+1234/, {
    timeout: 60_000,
  });

  // a computed index that is not the written one
  await replaceSource(page, source.replace("Toy (Turn 3) -> Toy 0", "Toy (Turn 3) -> Toy 1"));
  await expect(page.locator(".fp-status")).toContainText("Errors", { timeout: 30_000 });
  await expect(page.locator(".fp-problems-panel")).toContainText("FLICK-T003");

  // an escape that is no Unicode scalar, reported at its own span
  await replaceSource(page, source.replace("Symbol.Cons '🙂' \"ё\"", "Symbol.Cons '\\u{D800}' \"ё\""));
  await expect(page.locator(".fp-status")).toContainText("Errors", { timeout: 30_000 });
  await expect(page.locator(".fp-problems-panel")).toContainText("FLICK-S005");
  await expect(page.locator(".cm-lintRange-error").first()).toHaveText("\\u{D800}");
});
