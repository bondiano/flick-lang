import { expect, test } from "@playwright/test";
import { ready, replaceSource } from "./helpers.ts";

test("playground defaults to main, switches to latest release, and differentiates main-only syntax", async ({ page }) => {
  await page.goto("/play/");
  await ready(page);

  const switcher = page.getByRole("group", { name: "Compiler version" });
  await expect(switcher).toBeVisible();
  const mainBtn = switcher.getByRole("button", { name: "main", exact: true });
  const releaseBtn = switcher.getByRole("button", { name: /^v\d+\.\d+\.\d+$/ });
  await expect(mainBtn).toHaveAttribute("aria-pressed", "true");
  await expect(releaseBtn).toHaveAttribute("aria-pressed", "false");
  await expect(page.locator(".fp-status")).toContainText("Flick main");

  // Switch to the latest release compiler and run Hello.
  const releaseTag = (await releaseBtn.textContent())?.trim() ?? "";
  await releaseBtn.click();
  await expect(releaseBtn).toHaveAttribute("aria-pressed", "true");
  await expect(page.locator(".fp-status")).toContainText(`Flick ${releaseTag}`, { timeout: 60_000 });
  await expect(page.locator(".fp-status")).toContainText("Type-checked", { timeout: 30_000 });

  await page.getByRole("button", { name: "Run", exact: true }).click();
  await expect(page.locator(".fp-output")).toContainText("Hello from Flick", { timeout: 60_000 });

  // `linear type` exists on `main` (post-v0.3.0), not on `v0.3.0`.
  if (releaseTag === "v0.3.0") {
    const mainOnly = "module Main exposing (Token)\n\nlinear type Token = Token\n";
    await replaceSource(page, mainOnly);
    await expect(page.locator(".fp-status")).toContainText("Errors:", { timeout: 30_000 });

    await mainBtn.click();
    await expect(mainBtn).toHaveAttribute("aria-pressed", "true");
    await expect(page.locator(".fp-status")).toContainText("Type-checked", { timeout: 30_000 });
  }
});

test("tour lesson exposes compiler selector and autoruns under latest release", async ({ page }) => {
  await page.goto("/tour/hello/");
  await ready(page);

  const switcher = page.getByRole("group", { name: "Compiler version" });
  await expect(switcher).toBeVisible();
  const releaseBtn = switcher.getByRole("button", { name: /^v\d+\.\d+\.\d+$/ });
  const releaseTag = (await releaseBtn.textContent())?.trim() ?? "";

  await releaseBtn.click();
  await expect(page.locator(".fp-status")).toContainText(`Flick ${releaseTag}`, { timeout: 60_000 });
  await expect(page.locator(".fp-output")).toContainText("Hello from Flick", { timeout: 60_000 });
});
