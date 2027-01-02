import { fileURLToPath } from "node:url";
import { expect, test, type Page } from "@playwright/test";
import { rolldown } from "rolldown";

async function start(page: Page, deferred = false) {
  const bundle = await rolldown({
    input: fileURLToPath(new URL("./fixtures/command-policies.mjs", import.meta.url)),
    platform: "browser",
  });
  const { output } = await bundle.generate({ format: "iife", codeSplitting: false });
  await bundle.close();
  await page.setContent(`<main${deferred ? " data-deferred" : ""}></main><button id="stop">Stop</button><output></output>`);
  await page.addScriptTag({ content: output[0].code });
}

test("typing in the middle preserves the selection until the command updates the model", async ({ page }) => {
  await start(page, true);
  const field = page.getByRole("textbox");
  await field.focus();
  await field.press("Home");
  await field.press("ArrowRight");
  await field.pressSequentially("XY");
  await expect(field).toHaveValue("aXYbcd");
  await expect(page.locator("output")).toHaveText("start aXbcd cancel aXbcd start aXYbcd");
  await page.getByRole("button", { name: "Stop" }).click();
  await expect(field).toHaveCount(0);
});

test("native clicks exhaust and typing replaces only the previous input command", async ({ page }) => {
  await start(page);
  const save = page.locator("main button");
  const input = page.getByRole("textbox");
  const log = page.locator("output");
  await save.click();
  await expect(log).toHaveText("start save");
  await input.fill("one");
  await expect(log).toHaveText("start save start one");
  await save.click();
  await expect(save).toHaveText("Save 3");
  await input.fill("two");
  await expect(log).toHaveText("start save start one cancel one start two");
  await page.getByRole("button", { name: "Stop" }).click();
  await expect(log).toHaveText("start save start one cancel one start two cancel save cancel two closed");
  await expect(save).toHaveCount(0);
});
