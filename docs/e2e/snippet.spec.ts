import { expect, test } from "@playwright/test";
import { readFileSync } from "node:fs";

test("footer links reach /snippet/ on English landing and /ru/snippet/ on Russian docs", async ({ page }) => {
  await page.goto("/");
  const landingLink = page.locator("footer.home-footer").getByRole("link", { name: "Code image" });
  await expect(landingLink).toBeVisible();
  await landingLink.click();
  await expect(page).toHaveURL(/\/snippet\/$/);
  // The URL changes before the snippet stylesheet hides Starlight's duplicate heading.
  await page.waitForLoadState();
  await expect(page.getByRole("heading", { name: "Code image" })).toBeVisible();

  await page.goto("/ru/start/");
  const docsFooterLink = page.locator(".site-doc-footer").getByRole("link", { name: "Картинка с кодом" });
  await expect(docsFooterLink).toBeVisible();
  await docsFooterLink.click();
  await expect(page).toHaveURL(/\/ru\/snippet\/$/);
  await page.waitForLoadState();
  await expect(page.getByRole("heading", { name: "Картинка с кодом" })).toBeVisible();
});

test("snippet generator renders highlighted Flick code, switches fonts/themes, analyzes via WASM, and exports PNG", async ({ page }) => {
  await page.goto("/snippet/");
  const canvas = page.locator("#flick-snippet-canvas");
  await expect(canvas).toBeVisible();

  // Wait for initial high-DPI canvas render.
  await expect
    .poll(async () => canvas.evaluate((el: HTMLCanvasElement) => el.width * el.height), { timeout: 30_000 })
    .toBeGreaterThan(100_000);

  // Wait for background WASM compiler readiness so `// ^?`, Format, errors, and inlay hints work.
  await expect(page.locator(".sn-hint-inline")).toContainText("Compiler ready", { timeout: 60_000 });
  // Initial `Greeting.fl` includes a `// ^?` pin whose callout adds vertical height above bare 21 lines (1404px at 2x).
  await expect
    .poll(async () => canvas.evaluate((el: HTMLCanvasElement) => el.height), { timeout: 15_000 })
    .toBeGreaterThan(1450);

  const captureSignature = async (): Promise<string> =>
    canvas.evaluate((el: HTMLCanvasElement) => {
      const ctx = el.getContext("2d");
      const px = ctx ? Array.from(ctx.getImageData(Math.floor(el.width / 2), Math.floor(el.height / 2), 1, 1).data).join(",") : "";
      const url = el.toDataURL("image/png");
      return `${el.width}x${el.height}:${px}:${url.length}:${url.slice(-64)}`;
    });

  const initialSig = await captureSignature();

  // Switch syntax highlighting theme -> canvas updates while keeping the `// ^?` callout.
  await page.getByRole("button", { name: "Tokyo Night", exact: true }).click();
  await expect(page.getByRole("button", { name: "Tokyo Night", exact: true })).toHaveAttribute("aria-pressed", "true");
  await expect.poll(captureSignature, { timeout: 15_000 }).not.toBe(initialSig);
  expect(await canvas.evaluate((el: HTMLCanvasElement) => el.height)).toBeGreaterThan(1450);

  // Switch coding font (Fira Code -> IBM Plex Mono).
  const fontGroup = page.getByRole("group", { name: "Font" });
  await fontGroup.getByRole("button", { name: "IBM Plex Mono", exact: true }).click();
  await expect(fontGroup.getByRole("button", { name: "IBM Plex Mono", exact: true })).toHaveAttribute("aria-pressed", "true");

  // Toggle inlay hints and verify canvas responds without error.
  const inlayToggle = page.getByRole("checkbox", { name: "Inlay type hints" });
  await inlayToggle.click();
  await expect(inlayToggle).toHaveAttribute("aria-checked", "true");

  // Switch to Missing service preset and immediately change theme; error box must still render (> 1120px vs 1068px bare).
  await page.getByRole("button", { name: "Missing service", exact: true }).click();
  await page.getByRole("button", { name: "Catppuccin Mocha", exact: true }).click();
  await expect(page.locator(".sn-dims")).toContainText("Audit.png");
  await expect
    .poll(async () => canvas.evaluate((el: HTMLCanvasElement) => el.height), { timeout: 15_000 })
    .toBeGreaterThan(1120);

  // Click Fit to code and verify width updates cleanly.
  await page.getByRole("button", { name: "Fit to code", exact: true }).click();
  await expect(page.locator(".sn-error-banner")).toHaveCount(0);

  // Download PNG and verify valid PNG file header (`89 50 4E 47`).
  const downloadPromise = page.waitForEvent("download");
  await page.getByRole("button", { name: "Download PNG", exact: true }).click();
  const download = await downloadPromise;
  expect(download.suggestedFilename()).toBe("Audit.png");
  const filePath = await download.path();
  expect(filePath).toBeTruthy();
  const bytes = readFileSync(filePath!);
  expect(Array.from(bytes.subarray(0, 4))).toEqual([0x89, 0x50, 0x4e, 0x47]);
  expect(bytes.byteLength).toBeGreaterThan(5_000);
});
